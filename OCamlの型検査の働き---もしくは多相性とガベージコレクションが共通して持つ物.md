http://okmij.org/ftp/ML/generalization.html の翻訳

# OCamlの型検査の働き - もしくは多相性とガベージコレクションが共通して持つ物
# How OCaml type checker works -- or what polymorphism and garbage collection have in common

There is more to Hindley-Milner type inference than the Algorithm W.
アルゴリズムWと言っただけではヒンドリー·ミルナーの型推論の説明として不十分です。
In 1988, Didier Rémy was looking to speed up the type inference in Caml and discovered an elegant method of type generalization. 
1988年ディディエ·レミー(Didier Rémy)はCamlの型推論を高速化するために型推論のエレガントな方法を発見しました。
 Not only it is fast, avoiding the scan of the type environment. 
この方法は高速なだけではなく型環境のスキャンを回避します。
It smoothly extends to catching of locally-declared types about to escape, to type-checking of universals and existentials, and to implementing MLF.
これは、ローカルに宣言された型のエスケープの捕捉や、普遍的で実存の型チェックそしてMLFの実装を滑らかに拡張します。 

Alas, both the algorithm and its implementation in the OCaml type checker are little known and little documented.
悲しいかな、OCamlの型検査アルゴリズムとその実装の両方があまり知られておらず、ドキュメントもあまりありません。
This page is to explain and popularize Rémy's algorithm, and to decipher a part of the OCaml type checker.
このページではレミのアルゴリズムの説明と普及を行い、OCamlの型チェックの一部を解読します。
The page also aims to preserve the history of Rémy's algorithm.
このページは、レミーのアルゴリズムの歴史を保存することを目指しています。

The attraction of the algorithm is its insight into type generalization as dependency tracking -- the same sort of tracking used in automated memory management such as regions and generational garbage collection. 
このアルゴリズムの魅力は、依存関係の追跡などの型の一般化への洞察です - 同じ様な追跡手法は、リージョンおよび世代別ガベージコレクションなどの自動メモリー管理で使用されます。

Generalization can be viewed as finding dominators in the type-annotated abstract syntax tree with edges for shared types.
一般化は、共有型のエッジを持つ型注釈付き抽象構文木に所有者を見つけることとみなすことができます。

Fluet and Morrisett's type system for regions and MetaOCaml environment classifiers use the generalization of a type variable as a criterion of region containment.
FluetとMorrisettのリージョン型システムや、MetaOCaml環境分類器ではリージョン封じ込めの判定基準として型変数の一般化を使用しています。
Uncannily, Rémy's algorithm views the region containment as a test if a type variable is generalizable.
不思議なことに、レミーのアルゴリズムは型変数が一般化されたリージョン包含テストとみなせます。

## 1.Introduction
## 1.はじめに

This page started as notes taken to understand the OCaml type checking code, which is extensive, complex and hardly documented.
このページは、大規模で複雑かつ困難な文書化されていないOCamlの型チェックコードを理解するためのメモとしてスタートしました。
Digging through the code unearthed real gems. 
コー​​ドを調べることは本当に宝石を発掘することに似ています。
One of them, an efficient and elegant method of type generalization, is spotlight here.
ここではそのうちの一つの一般化の効率的かつエレガントな実装方法にスポットライトをあてます。

OCaml generalization is based on tracking of so-called levels of a type.
OCamlの一般化は、いわゆる型のレベルの追跡に基づいています。
The very same levels also ensure that types defined within a module do not escape into a wider scope.
同じレベルのモジュール内で定義された型は、より広い範囲にエスケープしないようにします。
Levels hence enforce the region discipline for locally introduced type constructors.
したがってレベルは、局所的に導入された型構成子のための領域のルールを強化します。
It is intriguing how generalization and regions are handled so uniformly.
どのように一般化し、領域がうまく均一に処理するかは興味をそそります。
There are even more applications of levels in the OCaml type checker, for records with polymorphic fields and existentials.
レコードの多相型のフィールドと存在のためのOCamlの型チェック内のレベルの一層の応用があります。
MetaOCaml indirectly relies on levels to track the scope of future-stage bindings.
MetaOCamlは間接的に、将来の段階のバインディングの範囲を追跡するためにレベルに依存しています。
There is a common refrain in all these applications: tracking dependencies, computing region containment or dominators in data-dependency graphs.
これらのすべての応用に共通して抑えるものがあります：
依存関係を追跡し、リージョン封じ込めまたはデータ依存性グラフの所有者を計算する
One is immediately reminded of the region-based memory management by Tofte and Talpin.
一つはすぐにトフティ・タルピンによる領域ベースのメモリ管理に遡ります。
As Fluet and Morrisett showed, Tofte and Talpin type system for regions can be encoded in System F, relying on universal quantification to statically prevent allocated data from escaping their region.
FluetとMorrisettが示したように、トフティ・タルピン領域型システムは静的にその領域からエスケープする割り当てられたデータを防ぐために、普遍的な定量化に頼って、システムのFで符号化することができる。
Dually, the level-based generalization relies on detecting escapes of a type variable to determine its region and hence the place for its universal quantification.
二重に、レベルベースの一般化は、その普遍的な定量化のために、その領域ひいては場所を決定するために、型変数のエスケープを検出することに依存しています。

OCaml's generalization is a (partial) implementation of the algorithm discovered by Didier Rémy back in 1988. OCamlでの一般化は、1988年にディディエ·レミが発見したアルゴリズムの（部分的な）実装です。
The idea is to explicitly represent the sharing of types in the type-annotated abstract syntax tree.
アイデアは、明示的な型注釈付きの抽象構文木で型の共有を表現することです。
A type variable can only be quantified at a node that dominates all occurrences of that variable.
型変数は、その変数のすべての出現を所有ノードに定量化できます。
Generalization amounts to the incremental computation of graph dominators.
要するに一般化は、グラフ上の所有者の増分計算です。
Rémy's MLF is the natural outgrowth of this idea.
レミーのMLFはこのアイデアの自然な副産物です。

Unfortunately, Rémy's generalization algorithm and the underlying ideas are little known.
残念ながら、レミの一般化アルゴリズムと、基になるアイデアは殆ど知られていません。
The implementations, such as the one in OCaml, do not seem to be documented at all, aside from a couple of brief puzzling comments in the OCaml source code.
このようなOCamlの中で1のような実装は、さておき、OCamlのソースコードにある簡単な不可解ないくつかのコメント以外は、まったく文書化されていないようです。
They ought to be widely known. 
これらは広く知られるべきです。
Towards this goal, the present page sets to (i) motivate and explain the algorithm, expose its intuitions and sketch implementations; (ii) help decipher OCaml type checker.
この目標に向けて、現在のページを作成しました(i)動機やアルゴリズムを説明し、その直感やスケッチの実装を公開する;(ii)OCamlの型検査を解読するのに役立てる。

The second part of this page aims to be a commentary on a portion of the OCaml type-checker, and is, therefore, quite technical.
このページの後半では、OCamlの型チェッカの部分の解説になることを目指しているために非常に技術的です。
It refers to OCaml 4.00.1 type checking code, located in the directory typing/ of the OCaml distribution.
OCamlのディストリビューションのtyping/ ディレクトリにあるOCamlの4.00.1型検査コードを参照します。
The file typecore.ml is the core type checker: it annotates nodes of the abstract syntax tree with types and the typing environment.
typecore.mlファイルはコアの型チェッカーです：型や型環境の抽象構文木のノードの注釈があります。
To be precise, it transforms Parsetree (defined in parsing/parsetree.mli) into Typedtree.
正確に言うと、それは型付き木のパースツリーの変換処理です(parsing/parsetree.mliで定義されている)。
The file ctype.ml implements unification and level manipulation functions.
ctype.mlファイルは単一化とレベル操作の機能を実装しています。

I am indebted to Didier Rémy for his comments, explanations, intuitions and recollections of the discovery of the algorithm.
私はコメント、説明、直観やアルゴリズムの発見の記録でディディエ·レミにお世話になりました。
I thank Jacques Garrigue for helpful comments and explanations of more applications of levels within the OCaml type checker.
私は有益なコメントやOCamlの型チェッカー内のレベルのより多くの応用の説明については、ジャック·ガリク(Jack Garrigue)に感謝します。
Additional references provided by Matthew Fluet and Baris Aktemur are gratefully acknowledged.
マシューFluetとバリスAktemurによって提供された追加の参考資料を感謝をもって掲載します。

#### Version
#### バージョン

The current version is February 2013.
現在のバージョンは2013年2月です。

#### References
#### 参考資料

Didier Rémy: Extension of ML Type System with a Sorted Equational Theory on Types
ディディエ·レミー：種類でソート等式理論とML型システムの拡張 

Research Report 1766, Institut National de Recherche en Informatique et Automatique, Rocquencourt, BP 105, 78 153 Le Chesnay Cedex, France, 1992. 
研究報告1766, フランス国立情報学自動制御研究所(INRIA), ロカンクール(地名), 私書箱 105, 78 153 ル・シェネ セデックス, フランス, 1992年

< ftp://ftp.inria.fr/INRIA/Projects/cristal/Didier.Remy/eq-theory-on-types.ps.gz >

Matthew Fluet and J. Gregory Morrisett: Monadic Regions 
マシュー・フレットとJ.グレゴリー・モリセット：モナディックリージョン

J. Functional Programming, 2006, v16, N4-5, pp. 485-545. 
J. 関数プログラミング 2006, v16, N4-5, 485-545ページ
The paper shows that parametric polymorphism is all that needed for a sound type system of memory regions.
論文では、パラメトリック多相性は、メモリ領域の探索型システムのために必要とされる全てであることを示しています。

## 2.Generalization
## 2.一般化

This background section reminds the type generalization in the Hindley-Milner type system, stressing subtle points and inefficiencies of the naive implementation.
この背景のセクションでは、ヒンドリー·ミルナー型システムでの型一般化まで遡って単純な実装の捉えがたい点や非効率性を取り上げます。
These inefficiencies motivated Rémy's discovery of the level-based generalization algorithm.
これらの非効率はレベルベース一般化アルゴリズムのレミの発見の動機となっています。

Recall that generalization GEN(G,t) of the type t with respect to the type environment G is quantifying free type variables of t that do not occur as free in G. 
型環境Gで定量化されたGの中では自由でない自由型変数tに対する型tの一般化GEN(G,t)を再帰呼び出します

In Greek: GEN(G,t) = ∀ α1 ... αn. t where {α1 ... αn} = FV(t) - FV(G). 
形式的には：GEN(G,t) = ∀ α1 ... αn. t where {α1 ... αn} = FV(t) - FV(G)。
A Hindley-Milner system applies the generalization, to convert a type to a type schema, when type checking let:
ヒンドリー·ミルナーシステムはタイプスキーマ、型チェックLetの型を変換するために、一般化を適用します:

```
G |- e : t    G, (x:GEN(G,t)) |- e2 : t2
----------------------------------------
G |- let x = e in e2 : t2
```

That is, when inferring the type for let x = e in e2, a free type variable in the type of e is quantified if the type variable does not occur in the type environment.

つまり、（let x = e in e2）を推論するときに、型変数が型環境に存在していない場合は、eの型の中にある自由型変数が定量化されるのです。

ML adds another condition for generalization, so-called value restriction: the type of e is generalized only if e, by the look of it, has no visible side-effect -- technically, e passes the syntactic test of being nonexpansive.
MLは値制限、いわゆる一般化のための別の条件を追加します: eの見た目が副作用がない場合にeの型は一般化されます - 技術的には、eは非拡大であることの構文上のテストにパスします。
OCaml relaxes the value restriction, see later on this page.
OCamlは値制約を緩和し、後でこのページを参照してください。

Here is a trivial example of generalization:
ここでは一般化の簡単な例を次に示します:

```
fun x -> let y = fun z -> z in y
(* 'a -> ('b -> 'b) *)
```

The type checker infers for fun z -> z the type β->β with the fresh, and hence unique, type variable β.
型チェッカーは fun z -> z の型を新鮮な型であるユニークな型変数 β を用いて β->β と推論します。
The expression fun z ->z is syntactically a value, generalization proceeds, and y gets the type ∀β.β->β.
式```fun z -> z```は、構文的に一般化可能な値であり、yの型は∀β.β->βです。
Because of the polymorphic type, y may occur in differently typed contexts -- may be applied to arguments of different types, -- as in
なぜならば、次に示すようにyは異なる型付けされたコンテキストで存在する可能性がある - 異なる型の引数に適用することができる - 多相型だからです:

```
fun x -> 
  let y = fun z -> z in
  (y 1, y true)
(* 'a -> int * bool *)
```

Generalization Gen(G,t) quantifies over only those free type variables of t that do not occur in G.
一般化GEN(G,t）はGの上には存在しない自由型変数tだけを定量化します。
This condition is subtle but crucial: without it, the unsound type α->β is inferred for the function
この条件は微妙ですが、極めて重要です:これなしでは、不健全な型α->β関数に推論されます

```
fun x -> let y = x in y
```

To elaborate: to infer the type of a function, we infer the type of its body in the environment in which x:α where α is a fresh type variable. 
詳しく説明するには、次のように関数の型を推論する、我々はしている環境での身体のタイプ推論α：x αは、新鮮な型の変数です。

The form let y=x in ... adds to the environment y: Gen(x:α,α).
let y = x in ... の形式で環境y:GEN(x:α, α)に追加されます。

Clearly α does occur in the environment x:α. 
明らかにαは、環境α:x内に存在します。

If we quantify over it nevertheless, y receives the polymorphic type ∀α.α, which can then be instantiated to any type.
我々はそれにもかかわらず、その上に定量化した場合、yは多相型の受け取り∀のα.α、任意の型にインスタンス化することができます。

The result is the function that ostensibly converts its argument to the value of any type whatsoever.
結果は表向きはいかなる型の値に引数を変換する関数です。


Therefore, for the soundness of the type system, we must make sure that the type variable to quantify does not occur in the type environment.
そのため、型システムの健全性のために、我々は定量化するための型変数の型が環境内に存在していないことを確認する必要があります。

Naively, we could scan the type environment, looking through the type of each binding -- in fact, the original Caml did exactly that. 
単純に、我々はタイプの環境を各バインディングの種類からの眺め、スキャンできました - 実際に、オリジナルのCamlのはまさにそれをやったのです。

The type environment however can be very large.
しかしながら型環境は非常に大きくすることができます。

Typically ML functions contain long sequences of lets.
通常のML関数は、letの長い列が含まれているでしょう。

A non-recursive let has in its type environment the bindings of all previous lets; the environment of a recursive let has the bindings of all let siblings. 
非再帰のletはその型環境で以前のすべてのletsのバインディングを持っており、再帰letの環境はすべてのletの兄弟のバインディングを持っています。

Searching the environment as part of the generalization for a single let takes time linear in the function size; the type checking of the whole program will be quadratic then.
1つのletのための一般化の一部として、環境の探索は関数サイズに正比例した時間がかかります;
プログラム全体の型チェックをすると二次になります。

(Except for pathological cases, Hindley-Milner type inference scales nearly linearly with the program size.) 
(例外的な場合を除き、Hindley-Milnerの型推論は、プログラムサイズとほぼ線形にスケーリングされます。)

The inefficient generalization was one of the main reasons for the slow speed of Caml compilation, Didier Rémy recalls. 
非効率的な一般化はCamlのコンパイルの低速の主な理由の一つであったと、ディディエ·レミー氏は振り返ります。

Bootstrapping the compiler and type checking two mutually recursive functions for compiling patterns and expressions took 20 minutes.
2相互再帰関数を型チェックするとコンパイラをブートストラップし、パターンと式をコンパイルするのに20分を要しました。

There has to be a way to avoid scanning the environment.
環境のスキャンを回避する方法がなければなりません。

The next section gives the idea.
次のセクションでは、アイデアを提供します。

## Unsound generalization as memory mismanagement
## メモリ管理ミスなどがある不完全な一般化

This section begins to introduce the ideas behind Rémy's algorithm, relating them to region-based memory management.
このセクションでは、領域ベースのメモリ管理にそれらを関連して、レミのアルゴリズムの背後にあるアイデアを導入し始めます。
For concreteness we will be using a toy Hindley-Milner type inferencer.
具体性のために我々はtoyのHindley-Milner型推論を使用することにします。
In this section, the inferencer has the unsound generalization function that quantifies free type variables in a type with no regard for the environment.
このセクションでの、型推論器は脆弱な環境とは関係ない型に自由型変数を定量化一般化機能を持ちます。
We type check in detail three trivial examples, and relate the inferring of unsound types with the common problems of the manual memory management, releasing memory still in use.
私たちは詳細に3簡単な例を確認して入力し、まだ使用中のメモリを解放する手動のメモリ管理の一般的な問題との脆弱な型推論を関連付けます。
The unsound generalization will be fixed in the next section, drawing the inspiration from the standard methods of preventing premature deallocation of resources.
不完全な一般化は、次のセクションで修正しますが、リソースの早期割り当て解除を防止する標準的な方法からインスピレーションを引き出します。

Although our Hindley-Milner type inferencer is toy, it shares many implementation decisions (and even some function names) with the real OCaml type checker. Understanding it will help when we turn to OCaml internals later on this page.
我々のHindley-Milner型推論はおもちゃとはいえ、実際のOCamlの型検査と多くの実装方法（さらにいくつかの関数名）を共有しています。後でこのページはOCamlの内部の理解に取りかかったときに役立つでしょう。

Our toy language is the standard pure lambda-calculus with let.
我々のtoy言語は、letのある標準的な純粋なλ計算です。
Its expressions are
その式は以下のようになっています。

```
     type exp = 
       | Var of varname                      (* 変数 *)
       | App of exp * exp                    (* 適用: e1 e2      *)
       | Lam of varname * exp                (* 抽象: fun x -> e *)
       | Let of varname * exp * exp          (* let x = e in e2 *)
```

Types are comprised of type variables, quantified type variables and function types:
型は型変数、定量化された型変数と関数の型で構成されています:

```
     type qname = string
     type typ = 
       | TVar of tv ref               (* 型 (schematic) 変数 *)
       | QVar of qname                (* 定量化型変数 *)
       | TArrow of typ * typ
     and tv = Unbound of string | Link of typ
```

Type schemas in the Hindley-Milner system are in the prenex form (that is, universal quantifiers are all outside), and so the quantifiers need not be represented explicitly.
Hindley-Milnerシステム内の型スキーマは（つまり、全称量化子は、すべて外にある）冠頭形であり、など量化子が明示的に表現する必要はありません。
Types with QVar are type schemas; without -- simple types.
型QVarは単純型ではなくタイプスキーマです;

In the Prolog tradition, type variables are represented as reference cells.
Prologの伝統では、型変数は参照セルとして表されます。
An unbound variable contains the null or the self pointer -- or, in our case, the name of the variable for easy printing.
unbound変数がNULLまたは自己のポインターが含まれています - あるいは、我々の場合、簡単にプリントできるの変数の名前です。
When a free type variable is unified with some type t', the reference cell is overwritten with the pointer to t'.
自由な型変数が何らかの型t'に単一化されたときに、参照セルはt'へのポインタで上書きされます。
To prevent cyclical (and, for us, unsound) types, the 'occurs check' is performed first: occurs tv t' traverses t' raising an exception if it comes across the type variable tv:
型が循環する事（そして、我々の不完全さ）を防ぐために、 'occurs check' が最初に実行されます: tv t'を含むトラバースt'は、型変数tvに遭遇した場合に例外を発生します:

```
     let rec unify : typ -> typ -> unit = fun t1 t2 ->
       if t1 == t2 then ()                   (* t1 and t2 are physically the same *)
                                             (* t1とt2 が物理的に同じ *)
       else match (t1,t2) with
       | (TVar ({contents = Unbound _} as tv),t') | (t',TVar ({contents = Unbound _} as tv)) -> 
           occurs tv t'; tv := Link t'
       | (TVar {contents = Link t1},t2) | (t1,TVar {contents = Link t2}) -> 
           unify t1 t2
       | (TArrow (tyl1,tyl2), TArrow (tyr1,tyr2)) ->
           unify tyl1 tyr1;
           unify tyl2 tyr2
       (* everything else is error *)
       (* 他はすべてエラー *)
```

The type checker is totally standard.
型チェッカーはまったくもって標準的な作りです。
It infers the type for the expression exp in the type environment env:
exp型の式をenv型の環境中で推論します：

```
     type env = (varname * typ) list
     let rec typeof : env -> exp -> typ = fun env -> function
       | Var x     -> inst (List.assoc x env)
       | Lam (x,e) -> 
           let ty_x = newvar () in
           let ty_e = typeof ((x,ty_x)::env) e in
           TArrow(ty_x,ty_e)
       | App (e1,e2) ->
           let ty_fun = typeof env e1 in
           let ty_arg = typeof env e2 in
           let ty_res = newvar () in
           unify ty_fun (TArrow (ty_arg,ty_res));
           ty_res
       | Let (x,e,e2) -> 
           let ty_e = typeof env e in
           typeof ((x,gen ty_e)::env) e2
```

The function newvar allocates a new TVar, with a unique name. 
newvar関数は一意の名前で、新しいTVarを割り当てます。
The function inst instantiates a type schema, that is, replaces each QVar with a fresh TVar.

関数instはタイプスキーマをインスタンス化する、すなわち、それぞれのQVarを新鮮なTVarに置き換えます。
It is also standard.
これもまた標準的で普通のやりかたです。
The generalization function is unsound: it quantifies all free variables in the type regardless of the environment:
一般化関数は未完成です: 環境内の型に関係なくすべての自由変数を定量化してしまいます:

```
let rec gen : typ -> typ = function      (* 未完成! *)
  | TVar {contents = Unbound name} -> QVar name
  | TVar {contents = Link ty}      -> gen ty
  | TArrow (ty1,ty2)               -> TArrow (gen ty1, gen ty2)
  | ty -> ty
```

The quantification replaces a TVar with the corresponding QVar.
定量化は、TVarを対応するQVarで置き換えます。
The original TVar is hence implicitly deallocated: When a free variable is bound, it 'disappears', being replaced by the 'pointer' to the binder.
元のTVarは以下の理由で暗黙的に割り当てを解除されています: 自由変数がバインドされると、バインダーに対する「ポインタ」で置き換えられ、「消える」ため。

With respect to type variables, typeof allocates free variables, unifies them, and deallocates, after quantification.
変数の型に関して、typeofは定量化した後に、自由変数を割り当て、それらを単一化して、割り当てを解除します。
Let us type check simple examples observing the sequence of these three main operations that affect free type variables. 
自由型変数に影響を与え、これらの3つの主要な一連の動作を観察する簡単な例を確認して入力してみましょう。
The first example is the one where nothing should go wrong:
最初の例は、何も間違っていないはずです。

```
fun x -> let y = fun z -> z in y
```

The trace of type-checking, showing only type-variable related operations, is as follows.
次のように型チェックのトレースは、唯一の型変数に関連する動作を示します。

```
1    ty_x = newvar ()          (* fun x -> ...               *)
2      ty_e =                  (* let y = fun z -> z in y    *)
3         ty_z = newvar ();    (* fun z -> ...               *)
3         TArrow(ty_z,ty_z)    (* 以下に対して推論: fun z -> z  *)
2      ty_y = gen ty_e         (* ty_z がfreeなまま等          *)
2      deallocate ty_z         (* 定量化し消す                 *)
1    TArrow(ty_x, inst ty_y)   (* 以下に対して推論: fun x -> ...*)
```

The number in the first column is the depth for the recursive invocations of typeof.
最初の列の数は、typeofの再帰呼び出しの深さです。
Since typeof recurs on each non-leaf node of the abstract syntax tree (AST), this recursive invocation depth is the depth in the AST of the node being type checked. 
以来、typeofは、抽象構文木（AST）の各非リーフノードに再発、この再帰呼び出しの深さがチェックノード人間タイプのASTにおける深さである。
The inferred type is 'a -> 'b -> 'b, as expected.
推論された型は、期待どおり 'a -> 'b -> 'b です。
Nothing went wrong.
何も間違っていません。

The second example is the one we saw before, for which the unsound generalization gives the unsound type 'a->'b:
第二の例は、'a->'b は不健全な一般化は不完全な型を与えるために、前に示したものです：

```
fun x -> let y = x in y
```

Diagramming the TVar operations as before reveals the problem:
図TVarの前に、問題を明らかにするなどの操作を：


```
1    ty_x = newvar ()          (* fun x -> ...                 *)
2      ty_e =                  (* let y = x in y               *)
3         inst ty_x            (* xについて推測し、ty_xと同じ   　 *)
2      ty_y = gen ty_e         (* ty_xは、freeのままで、ある      *)
2      deallocate ty_x         (* 定量化、及び削除                *) 
1    TArrow(ty_x, inst ty_y)   (* 以下の推論: fun x -> ...       *)
```

The type variable ty_x is part of the return type, used at depth 1 -- and yet it is quantified and disposed of at depth 2.
型変数ty_xは深さ1で使用し、戻り値の型の一部であり-そして、まだそれは、深さ2で定量し、処分される。We disposed of the value still in use.
私たちは、まだ使用中の値を処分した。

The third example is also problematic.
第三の例にも問題がある。
The unsound generalization again gives the unsound type ('a->'b) -> ('c ->'d):
不健全な一般化は再び不健全型与える ('a->'b)('c->'d）を：

```
     fun x -> let y = fun z -> x z in y
```

The diagram shows a memory management problem again:
図は、再びメモリ管理の問題を示しています。

```
     1    ty_x = newvar ()          (* fun x -> ...               *)
     2      ty_e =                  (* let y = ...                *)
     3         ty_z = newvar ()     (* fun z -> ...               *)
     4           ty_res = newvar () (* typechecking: x z          *)
     4           ty_x :=            (* as the result of unify     *)
     4              TArrow (ty_z,ty_res)
     4           ty_res             (* inferred for: x z          *)
     3         TArrow(ty_z,ty_res)  (* inferred for: fun z -> x z *)
     2      ty_y = gen ty_e         (* ty_z, ty_res remain free   *)
     2      deallocate ty_z         (* quantified and disposed of *)
     2      deallocate ty_res       (* quantified and disposed of *)
     1    TArrow(ty_x, inst ty_y)   (* inferred for: fun x -> ... *)

     1 ty_x = newvar（）（* fun x - > ... *）
     2 ty_e =（* = ... * Yを聞かせて）
     3 ty_z = newvar（）（* fun z - > ... *）
     4 ty_res = newvar（）（* 型チェック：x z *）
     4 ty_x：=（* unify の結果として *）
     4 TArrow（ty_z、ty_res）
     4 ty_res（* 推論：x z *）
     3 TArrow（ty_z、ty_res）（* 推論：fun z -> x z *）
     2 ty_y = GENのty_e（* ty_z、ty_resは無料のまま *）
     2 DEALLOCATEのty_z（*定量化し、処分 *）
     2 DEALLOCATEのty_res（*定量化し、処分 *）
     1 TArrow（ty_x、instのty_y）（* 推論：fun x - > ... *）
```

The type variables ty_z and ty_res are quantified over and hence disposed of at depth 2, and yet they are part of TArrow (ty_z,ty_res) that is assigned to ty_x, which, in turn, is part of the result.
型変数ty_zとty_resは以上の定量化、したがって、深さ2で処分し、まだ彼らはの一部であるTArrow（ty_z、ty_res）に割り当てられているty_x今度は、結果の一部である、。

All unsound examples had a 'memory management problem', deallocating memory (TVar) still being used.
すべての不健全な例としては、メモリ（割り当て解除、 メモリ管理の問題を「持っていたTVAR）まだ使用されています。
This is no accident.
これは偶然ではない。
When a type variable is quantified over, later on it can be instantiated with any type whatsoever, with no limitations and in any context.
型変数が上の定量化されたときに、後でそれが制限なしで、どの文脈で、いかなる種類でインスタンス化することができます。
However, if a type variable also appears in the type environment G, no longer can we replace the type variable with any type without affecting the rest of the type checking.
しかし、型変数はまたタイプの環境に表示されている場合、G、もはや我々は型チェックの残りの部分に影響を与えることなく、任意の型の型変数を置き換えることはできません。
Likewise, when we free a piece of memory, we give the run-time the permission to reallocate it and overwrite with arbitrary data.
我々は、メモリの一部を解放するときも同様に、我々は、実行時 ​​にそれを再割り当てし、任意のデータを上書きする許可を与える。
The rest of our program should not depend on what happens later with the deallocated memory -- provided it was really free, not needed further in the program.
私たちのプログラムの残りの部分は、解放済みのメモリと、後で何が起こるかに依存してはならない-プログラムでは、さらに必要ではない、それは本当に無料だった。
In fact, one may define `memory not in use' as arbitrary non-deterministic changes to that memory not affecting the rest of the program.
実際には、1はそのメモリへの任意の非決定論的な変更は、プログラムの他の部分に影響を与えないように「メモリ使用していない定義することもできます。
Deallocating memory still in use will affect the rest of the program -- often, crash it.
まだ使用中のメモリの割り当てを解除すると、プログラムの他の部分に影響を与えます-多くの場合、それをクラッシュ。
Incidentally, unsound types inferred for our examples often lead to the same result.
ところで、私たちの例については、推測され不健全なタイプは、多くの場合、同じ結果につながる。

#### References
#### 参考資料

[unsound.ml](http://okmij.org/ftp/ML/generalization/unsound.ml) [9K] 

Complete code for the toy type inferencer with the unsound generalization, with many more examples of unsound inference
不健全推論のより多くの例との不健全な一般化とtoyの型推論の完全なコード


## 3. Efficient generalization with levels
## 3. レベルの効率的な一般化

This section continues the exposition of the ideas behind Rémy's algorithm.
このセクションでは、レミーのアルゴリズムの背後にあるアイデアの博覧会を続けています。
Now that we have seen how the unsound generalization relates to the releasing of memory still in use, we apply the standard fix for premature deallocation -- ownership tracking, or regions -- and cure the unsound generalization without much overhead.
所有権の追跡、または地域- -今、私たちは不健全一般化がまだ使用中のメモリの解放に関連する方法を見てきたので、早すぎる解放するための標準的な修正プログラムを適用し、多くのオーバーヘッドなしで不健全な一般化を治す。
We develop two algorithms.
我々は2つのアルゴリズムを開発。
The simpler one, sound_eager, is motivated and explained in this section.
シンプルな1、sound_eager、やる気と、このセクションで説明されています。
The optimal sound_lazy, which captures the main features of the Rémy algorithm, is presented next.
最適なsound_lazyレミアルゴリズムの主な特徴を捉え、次の提示されている。

Clearly, before deallocating memory we must check if it is still in use.
それはまだ使用されている場合、明らかに、メモリの割り当てを解除する前に、我々は確認する必要があります。
Naively, we could scan all memory known to be in use looking for references to the deallocation candidate -- in other words, do the full garbage-collection marking pass and see if our piece of memory got marked.
換言すれば、フルガベージコレクションがパスをマークしないとメモリの我々のピースがマークされてしまったかどうか - 単純に、我々は解放候補への参照を探して使用中であることが知られているすべてのメモリをスキャン可能性があります。
Put it this way, the check seems awfully expensive.
このようにそれを入れて、チェックは非常に高価なようです。
At least we should wait until garbage accumulates, to collect it en masse.
ゴミが蓄積されるまで少なくとも我々は一斉にそれを収集するために、待つ必要があります。
Alas, in the Hindley-Milner type system we cannot delay quantification arbitrarily, since the generalized type can be used right away.
一般的な型をすぐに使用することができるため、悲しいかな、Hindley-Milner型システムでは、我々は、任意に定量化​​を遅らせることができません。

More promising is ownership tracking, associating an allocated resource with an owner, an object or a function activation.
より有望な所有者、オブジェクトまたは関数の活性化と割り当てられたリソースの関連付け、所有権の追跡している。
Only the owner may deallocate its resources.
唯一の所有者は、そのリソースの割り当てを解除することがあります。
A similar strategy is regions, which are areas of memory for heap-allocated data created by a lexically-scoped letregion primitive.
同様の戦略は、レキシカルスコープで作成されたヒープに割り当てられたデータのためのメモリ領域である領域、あるletregionプリミティブ。
When letregion goes out of scope, its whole whole region is summarily deallocated.
ときはletregionがスコープの外に出ると、その全体、地域全体が即決割当て解除される。
This idea matches the generalization well.
この考えはうまく一般化と一致します。
In the Hindley-Milner system, generalization is always a part of let.
Hindley-Milnerシステムでは、一般化は、常にの一部でみましょう。
A let-expression let x = e in e2 is the natural owner of all type variables allocated when inferring the type of e.
のlet式はE2のX = Eましょうのタイプ推論するときに割り当てられるすべての型の変数の自然な所有者であるEは。
When the type of e is found, all free type variables still owned by the let-expression can be disposed of, that is, quantified.
の入力したときにEが発見され、今でも所有するすべての自由な型変数のlet式は定量化され、つまり、処分することができる。

These intuitions underlie the sound and efficient generalization algorithms.
これらの直感は、健全かつ効率的な一般化アルゴリズムの基礎となる。
The first is sound_eager, described in the rest of the section.
最初はsound_eager節の残りの部分で説明し、。
Its code differs only in small, but significant, details from the toy Hindley-Milner inferencer from the previous section.
そのコードは、前のセクションのtoyHindley-Milnerのinferencerから、小さな、しかし重要な細部が異なっている。
We will only explain these small differences; the complete code is available below. 私たちは、これらの小さな違いを説明します。完全なコードを以下に提供されています。
The main difference is that free type variables, albeit unbound, are now owned, and contain the `pointer' to their owner.
主な違いは、自由型変数は、バインドされていないとはいえ、今所有し、その所有者に`ポインタ'が含まれているということです。
The owner, always a let expression, is identified by a positive integer called level.
常に所有者、のlet式は、と呼ばれる正の整数で識別されるレベル。
This level is essentially the de Bruijn level, only referring to the owner rather than the binder.
このレベルでは、所有者だけではなく、バインダーを参照して、本質的にデBruijnグラフレベルです。
That is, the level is the nesting depth of the owning let expression in the abstract syntax tree (AST); level 1 corresponds to the (implicit) top-level let.
つまり、レベルが所有しているのネストの深さでみましょ抽象構文木（AST）中での発現を、レベル1（暗黙の）トップレベルのに対応しましょう。
(Incidentally, although both lets in (let x = e1 in eb1, let y = e2 in eb2) have level 2, no confusion can arise as neither let is in each other scope and hence their regions are disjoint.)
（ちなみに、両方もののましょ年代に（）、yはEB2にE2を=しましょう、EB1でX = E1を聞かせてレベル2を持っているでもないように、混乱が生じないことができましょうが、深さはお互いにスコープ内にあるので、それぞれの地域が互いに素である。）
Since the depth of typeof recursion equals the AST depth of the expression it type checks, the level is equal to the let-expression's type checking recursion depth. 
のtypeof演算再帰それはチェックを入力し、式のASTの深さに等しく、レベルは以下のようになりましょう -式の型チェックの再帰の深さ。
That depth is simple to determine, with the help of one reference cell.
その深さは、1参照セルの助けを借りて、判断するのは簡単です。

     type level = int
     let current_level = ref 1
     let enter_level () = incr current_level
     let leave_level () = decr current_level

The type inferencer maintains the let type-checking depth:
型推論は維持レット型チェックの深さを：


     let rec typeof : env -> exp -> typ = fun env -> function
       ... (* the other cases are the same as before *)
           (*その他の場合は、以前と同じです *)
       | Let (x,e,e2) -> 
           enter_level ();
           let ty_e = typeof env e in
           leave_level ();
           typeof ((x,gen ty_e)::env) e2

The only change to the main type-inference function was adding enter_level and leave_level to track the level.
主型推論機能への唯一の変更点は、追加したenter_levelとleave_levelをレベルを追跡するために。
The rest of typeof is literally the same as in the original toy version.
残りのtypeof演算は文字通り、オリジナルのtoyのバージョンと同じです。

Free type variables now carry the level identifying their owner.
自由な型変数は現在、彼らの所有者を特定するレベルを運ぶ。
A freshly allocated type variable receives the current_level, meaning that its owner is the latest let being type-checked.
新鮮に割り当てられた型の変数を受信current_levelをその所有者が最新のものであることを意味し、letの型チェックされる。
(In region-based memory management, all new memory is allocated in the innermost alive region.)
（リージョンベースメモリ管理では、すべての新しいメモリは、最も内側の生き領域で割り当てられます。）


     type typ = 
       | TVar of tv ref               (* type (schematic) variable タイプスキーム変数 *)
       | QVar of qname                (* quantified type variable 定量化型変数 *)
       | TArrow of typ * typ
     and tv = Unbound of string * level | Link of typ
     
     let newvar : unit -> typ =
      fun () -> TVar (ref (Unbound (gensym (),!current_level)))

Just as an assignment may change the owner of an allocated memory, unification may change the level of a free type variable.
割り当ては、割り当てられたメモリの所有者を変更することがあり同じように、統一は自由型変数のレベルを変更することがあります。
For example, if ty_x and ty_y are both free, ty_y has level 2, ty_x has level 1, and ty_x is unified with the type TArrow(ty_y,ty_y), the arrow type and its components are exported into region 1, and so the level of ty_y is changed to 1.
たとえば、ty_xとty_yは両方とも無料で、ty_yはレベル2があり、ty_xはレベル1があり、ty_xがタイプで統一されているTArrow（ty_y、ty_y） 、矢印の種類とその構成要素は、領域1に輸出されている、などレベルty_yを 1に変更する。
One may view the above unification as replacing all occurrences of ty_x with TArrow(ty_y,ty_y).
一つは、出現するすべての交換など上記の統一を見ることがty_xをしてTArrow（ty_y、ty_y） 。
Some occurrences may be outside the scope of the inner, level-2 let.
いくつかの発生は、内、レベル2の範囲を逸脱するものではありましょう。
Therefore, when the type checking of that inner let finishes, ty_y should not be deallocated.
したがって、その内側の型チェックのlet 仕上げ、ty_yは割り当てを解除すべきではありません。
With the updated ty_y level, it won't be. Thus unifying a free type variable ty_x with t has to update the levels of each free type variable ty_y in t to the smallest of ty_y and ty_x levels.
更新されたとty_yの レベル、それができなくなります。このように自由型変数統一ty_xをして、Tは 、それぞれフリータイプの変数のレベルに更新する必要がありますty_yにおけるTを最小にty_yとty_xレベル。
Unifying a free type variable with t also has to do the occurs check, which too traverses the type.
と自由な型変数を統一トンは、あまりにも種類を横断チェックを、発生した関係があります。
The two traversals can be merged.
2横断をマージすることができます。
The new occurs does the occurs check and updates the levels:
新規に発生しチェックを発生し、レベルが更新されません。

     let rec occurs : tv ref -> typ -> unit = fun tvr -> function
       | TVar tvr' when tvr == tvr' -> failwith "occurs check"
       | TVar ({contents = Unbound (name,l')} as tv) ->
           let min_level = 
             (match !tvr with Unbound (_,l) -> min l l' | _ -> l') in
           tv := Unbound (name,min_level)
       | TVar {contents = Link ty} -> occurs tvr ty
       | TArrow (t1,t2)            -> occurs tvr t1; occurs tvr t2
       | _ -> ()

The only difference from the original occurs code is the second clause in the pattern-match.
オリジナルとの唯一の違いが発生したコードは、パターンマッチの第二句です。
The unification code does not have to be modified at all.
統一コードは全く変更する必要はありません。
Finally, we fix the generalization function, to make it sound:
最後に、我々はそれが聞こえるように、一般化機能を修正。


     let rec gen : typ -> typ = function
       | TVar {contents = Unbound (name,l)} 
           when l > !current_level -> QVar name
       | TVar {contents = Link ty} -> gen ty
       | TArrow (ty1,ty2) -> TArrow (gen ty1, gen ty2)
       | ty -> ty

The change is minimal: the condition when l > !current_level. Recall the new typeof code:
変更は最小限に抑えられます。条件L> current_level！ 。新しい思い出してtypeof演算コード：


     let rec typeof : env -> exp -> typ = fun env -> function
       ... (* the other cases are the same as before *)
       ... (* その他の場合は、以前と同じです *)
       | Let (x,e,e2) -> 
           enter_level ();
           let ty_e = typeof env e in
           leave_level ();
           typeof ((x,gen ty_e)::env) e2

It invokes gen after the region established for type checking e exits.
それが起動するGENのタイプをチェックするために確立領域の後のE 終了します。
A free type variable still owned by that region will have the level greater than the current.
まだその領域が所有するフリータイプの変数は、現在よりも高いレベルを持つことになります。
Since the region is now dead, any such type variable may be deallocated, that is, quantified.
地域は今死んでいるので、どのようなタイプの変数は、つまり、定量化され、割り当て解除することができる。

These are all the changes of sound_eager from the unsound toy algorithm, which fix the type inference.
これらは、すべての変更されsound_eager型推論を修正不健全toyのアルゴリズムから。
Here is the old problematic example
ここでは、古い問題の例を次に示します。

```
fun x -> let y = x in y
```

Diagramming the TVar operations shows no problems now:
図TVarの操作は、今、問題がないことを表しています:

```
1  1   ty_x/1 = newvar ()          (* fun x -> ...                 *)
2  2     ty_e =                    (* let y = x in y               *)
3  2        inst ty_x/1            (* inferred for x, same as ty_x *)
2  1     ty_y = gen ty_e           (* ty_x/1 remains free, but is  *)
                                   (* level = current, can't       *) 
                                   (* quantify, can't dispose      *)
1  1   TArrow(ty_x/1, inst ty_y)   (* inferred for: fun x -> ...   *)


1 1 ty_x / 1 = newvar（）（*楽しいX  - > ... *）
2 2 ty_e =（* Yの*のY = Xをしましょう​​）
3 2研（※ty_xの*と同じX、のために推定される）/ 1をty_x
2 1 ty_y = GENのty_e（* ty_x / 1 *自由なままですが、ある）
                                   （*レベル=現在、できていない*） 
                                   （*を配置することはできません、定量化）
1 1 TArrow（ty_x / 1、研ty_y）（*に対して推論：楽しいX  - > ... *）
```

The first column of numbers shows the typeof recursion depth, or the depth of the AST node being type-checked.
番号の最初の列を示しtypeof演算再帰の深さ、またはASTノードが型チェックであることの深さを。
The number in the second column is the current_level, the let nesting depth.
2列目の数であるcurrent_level、せネストの深さ。
We write the level of a free type variable after the slash, as in ty_x/1.
我々のように、スラッシュの後の自由な型変数のレベルを記述しty_x / 1。
That variable is no longer quantified by gen at depth 2 (level 1) since ty_x/1 belongs to to the current, still active region 1.
その変数は、もはやすることによって定量化されていないGENため、深さ2の（レベル1）ty_x / 1現在、まだアクティブ領域1に属する。
Therefore, the inferred type is 'a->'a, as expected.
そのため、推論された型は、'a->'aです、期待どおり。

In a slightly more complex example,
もう少し複雑な例では、

```
fun x -> let y = fun z -> x in y
```

the type variable ty_x for the type of x is allocated at level 1, whereas ty_z is allocated at level 2.
型変数ty_xのタイプのXは、一方で、レベル1で割り当てられているty_zがレベル2に割り当てられている。
After the inner let, region 2, is finished, ty_z/2 will be quantified and disposed of, but ty_x/1 will not.
インナーた後のlet、領域2は、終了しty_z / 2が定量化され、処分されますが、ty_x / 1はありません。
The inferred type therefore is 'a->'b->'a.
推論された型は、そのためである'a->'b->'a。
The reader is encouraged to diagram other examples, to check that the inferred types are sound.
読者は、推論された型が健全であることを確認するために、他の例を図式化することが奨励されている。

Level tracking may look like reference counting.
レベルの追跡は、参照カウントのように見えることがあります。
However, rather than counting the number of users for a free type variable, we keep track of only one user, the one with the widest scope.
しかし、むしろ自由型変数のユーザー数を数えるよりも、私たちは、1つのユーザー、最も広い範囲で1を追跡する。
Level tracking does look a lot like generational garbage collection: Memory is allocated in the young generation, and summarily disposed of at the minor (youngest) collection, unless it is 're-parented' or referenced from the stack.
レベルの追跡は、世代別ガベージコレクションのように多くのことを見ていない：それは `再ペアレント」またはスタックから参照されていない限り、メモリは、若い世代に割り当てられ、略式マイナー（最年少）コレクションで処分されている。
The old generation does not have to be scanned for references to the new generation, since no such references are expected -- unless there was an assignment of a young value to the field of an old data structure.
古い世代はそのような参照が予想されていないので、新しい世代への参照のためにスキャンする必要はありません - 古いデータ構造体のフィールドに若い値の割り当てがあった場合を除きます。
A generational garbage collector (such OCaml GC) keeps track of inter-generational assignments.
世代別ガベージコレクタ（そのようなOCamlのGCは）は世代間の割り当てを追跡します。
At the minor collection, young data referred from the old are promoted to the old generation.
マイナーコレクションでは、古くから呼ば若きデータが古い世代に昇格している。
Type generalization indeed looks very similar to the minor GC collection.
タイプの一般化は確かにマイナーGCと非常によく似ています。

#### References
#### 参考資料

[sound_eager.ml](http://okmij.org/ftp/ML/generalization/sound_eager.ml) [10K] 

でtoyの型推論の完全なコードsound_eagerの今の音推論のより多くの例と一般化、
Complete code for the toy type inferencer with the sound_eager generalization, with many more examples of now sound inference

## 4. さらに効率的なレベルベースの​​一般化

このセクションでは、レミーのアルゴリズムの背後にあるアイデアの博覧会を継続して提供しsound_lazy、最適化されたバージョンのsound_eager前のセクションを購入する。sound_lazyのアルゴリズムが統一、一般化し、インスタンス化中に型を繰り返し、不要な横断を避けていて、このように共有を改善し、一般化またはインスタンス化する変数が含まれていない部分をコピーして回避します。自由な型変数と統一は一定の時間がかかるようにアルゴリズムは、発生したチェックとレベルの更新を遅らせます。レベルは徐々にオンデマンドで更新されます。すべてのすべてで、sound_lazyはレミーのアルゴリズムの主要なアイデアを具体化する。これらのアイデアのいくつかは、OCamlの型検査に実装されています。

最適化を実行するために、我々は種類の構文を変更します。であることを思い出してsound_eager、種類は自由または結合型の変数で構成されていたTVAR、（暗黙的に普遍的に）定量化された型変数のQVarと機能の種類TArrow。まず、一見無節操変更は、排除することであるQVarをとして-アクセス不能序数ωとして扱われるべきである-明確な代替手段として、非常に大きな正の整数を捧げるgeneric_level。フリータイプの変数TVARでgeneric_levelは定量化された型の変数であると解釈される。より実質的にすべてのタイプの、自由型変数だけではなく、今のレベルを持っている。複合型（のレベルTArrow 我々の場合は）、上、必ずしも正確な、そのコンポーネントのレベルにバインドされていません。タイプが生き領域に属している場合、言い換えれば、そのすべてのコンポーネントが生きている必要があります。それはすぐに（複合）型でである場合には次のgeneric_level、それは定量化された型変数を含むことができる。種類がでていない場合Contrapositively、generic_level、どんな定量化された変数が含まれていません。それはそれを横断せずにそのままそのため、このようなタイプのインスタンス化のタイプを返す必要があります。ジャンルレベルが現在のレベルよりも大きい場合も同様に、それは一般化する遊離型の変数を含んでもよい。一方、汎化機能があっても、レベルが等しいか、または現在よりも小さいタイプを横断する気にはなりません。これはレベルが共有を改善し、タイプのトラバースとrebuildingsをなくすどのように役立つかの最初の例である。

タイプ統一トンを自由型変数では、更新する必要がありますトン、後者のレベルが小さい場合は、型変数のレベルまでのレベルに。複合型の場合は、このような更新は、再帰型のすべてのコンポーネントのレベルを更新することを意味します。高価な横断を延期するために、我々は複合型の2レベルを与える：level_oldは種類の成分のレベルの上限です。level_new以下に等しく、level_oldは、更新後の型が持つべきレベルです。場合level_new <level_old、タイプ、レベルの更新を保留されています。の型の構文sound_eagerはこのためです。


     type level = int
     let generic_level = 100000000           (* OCaml の typing/btype.ml ようにする *)
     let marked_level  = -1                  (* for marking a node, to check*)
                                             (* for cycles                  *)
                                             (* ノードをマークするために、確認   *）
                                             (* サイクルの *）

     type typ = 
       | TVar of tv ref
       | TArrow of typ * typ * levels
     and tv = Unbound of string * level | Link of typ
     and levels = {mutable level_old : level; mutable level_new : level}


我々は説明していないmarked_levelを。自由型変数、各統一をチェック起こる統一と型チェックのアルゴリズムの複雑性を高め、費用がかかる。式全体が型チェックインされるまで、我々は今、このチェックを延期する。一方では、統一型でサイクルを作成することがあります。タイプトラバーサルはサイクル、またはリスク発散のために確認する必要があります。marked_levelは一時的に割り当てられているlevel_newタイプがトラバースされていることを示すために、複合型のもの。遭遇marked_levelを横断中に発生しますチェックエラーを発生させるサイクルを検出することを意味する。ところで、OCamlの型で、一般的に環状である：（、等）再帰的な型のオブジェクトおよび多型変異型チェックし、ときときに発生する再帰フラグが有効になっている。OCamlの型検査は、サイクルを検出して発散を避けるために、同様のマークされたレベルのトリックを使用しています。

sound_lazy統一はからいくつかの重要な相違点がありますsound_eagerを：


     let rec unify : typ -> typ -> unit = fun t1 t2 ->
       if t1 == t2 then ()                   (* t1 and t2 are physically the same *)
       else match (repr t1,repr t2) with
       | (TVar ({contents = Unbound (_,l1)} as tv1) as t1,      (* unify two free vars *)
         (TVar ({contents = Unbound (_,l2)} as tv2) as t2)) ->
            if l1 > l2 then tv1 := Link t2 else tv2 := Link t1  (* bind the higher-level var *)
       | (TVar ({contents = Unbound (_,l)} as tv),t')
       | (t',TVar ({contents = Unbound (_,l)} as tv)) -> 
           update_level l t';
           tv := Link t'
       | (TArrow (tyl1,tyl2,ll), TArrow (tyr1,tyr2,lr)) ->
           if ll.level_new = marked_level || lr.level_new = marked_level then
             failwith "cycle: occurs check";
           let min_level = min ll.level_new lr.level_new in
           ll.level_new <- marked_level; lr.level_new <- marked_level;
           unify_lev min_level tyl1 tyr1;
           unify_lev min_level tyl2 tyr2;
           ll.level_new <- min_level; lr.level_new <- min_level
       (* everything else is the unification error *)
     
     and unify_lev l ty1 ty2 =
       let ty1 = repr ty1 in
       update_level l ty1;
       unify ty1 ty2

     RECの統一をしてみましょう（標準） - >標準 - >ユニット=楽しいのT1 T2  - >
       t1とt2の場合==次に、（）（* t1とt2 *が物理的に同じ）
       他の試合（のreprのT1、T2のreprの）と
       | t1と（TVAR TV1として（{内容=非結合（_、L1）}）、（* 2自由VARSを統一）
         （T2としてTV2としてTVAR（{内容=非結合（_、L2）}））） - >
            もし、L1> L2、その後TV1：他に=リンクT2 TV2：=リンクT1（*バインド上位レベルのvar *）
       |（TVAR（テレビなど{内容=非結合（_、L）}）、T '）
       |（T '、TVARテレビなど（{内容=非結合（_、L）}）） - > 
           リットルt 'をupdate_level;
           テレビ：=リンクT '
       |（TArrow（tyl1、tyl2、LL）、TArrow（TYR1、TYR2、LR）） - >
           | ll.level_new = marked_level場合| lr.level_new = marked_levelその後
             failwith「サイクル：チェック起こる ";
           MIN_LEVEL =分ll.level_new lr.level_newにしましょう
           ll.level_new < -  marked_level; lr.level_new < -  marked_level;
           unify_lev MIN_LEVEL tyl1 TYR1;
           unify_lev MIN_LEVEL tyl2 TYR2;
           ll.level_new < -  MIN_LEVEL; lr.level_new < -  MIN_LEVEL
       （*他のすべては統一エラーは*）

どこに補助のreprは、OCamlののようなBtype.repr、自由変数または構築された型を返すバインド変数のリンクを追う。OCamlのとは異なり、我々は、パスの圧縮を行います。統一機能は、もはやチェックは行われません。そのため、誤って作成されたサイクルを検出するための努力をしなければなりません。自由変数を統一することになりまし浅い後に変数をバインドするために、一定の時間がかかるupdate_level。
機能update_levelは最適化されたアルゴリズムの重要な部分の一つです。多くの場合、それは単に指定されたレベルまでのタイプのレベルを更新することを約束。これは、一定の時間で動作し、タイプレベルだけ低下することがあることを不変に維持します。型変数のレベルがすぐに更新されます。複合型については、level_newは後者の方が小さければ、所望の新たなレベルに設定される。以前にあればまた、level_newとlevel_oldが同じで、型が入れているto_be_level_adjusted成分のレベルの後の更新のためのキュー。この作業キューは、（そのようなOCamlの中で1のような）世代別ガベージコレクタによって維持、若い古い世代から割り当てのリストに似ています。ちなみに、2の統一TArrowのタイプはとにかく種類を横断しなければならないので、それは道に沿ってレベルの更新を保留しません。


     let to_be_level_adjusted = ref []
     
     let update_level : level -> typ -> unit = fun l -> function
       | TVar ({contents = Unbound (n,l')} as tvr) -> 
           assert (not (l' = generic_level));
           if l < l' then
             tvr := Unbound (n,l)
       | TArrow (_,_,ls) as ty -> 
           assert (not (ls.level_new = generic_level));
           if ls.level_new = marked_level then failwith "occurs check";
           if l < ls.level_new then begin
             if ls.level_new = ls.level_old then
               to_be_level_adjusted := ty :: !to_be_level_adjusted;
             ls.level_new <- l
           end
       | _ -> assert false

保留中のレベルの更新は、一般化する前に実行する必要があります。結局のところ、保留中の更新がより広い領域にそれを推進して、型変数のレベルを減少させることができるため、定量化から変数を保存します。のみがこれらの型の-すべての保留中の更新は、しかし、強制する必要はありませlevel_old> current_level。それ以外の場合は、型は現時点での一般化なしの変数が含まれていない、レベルの更新は、さらに遅れる場合があります。

自由のための一般化機能検索TVARの不感領域に属している（つまり、そのレベルが現在よりも大きいか）とする自分のレベルに設定S generic_levelは、それゆえ、変数を定量化する。この関数は一般化する型の変数を含むことができるタイプの部分のみを横断する。タイプは（新）のレベルがある場合current_level以下と、そのすべてのコンポーネントは、ライブリージョンに属し、それゆえタイプが一般化の関係もありません。一般化した後、複合型を受け取りgeneric_levelをそれは定量化された型の変数が含まれている場合。その後、インスタンス生成関数は、したがって、唯一のレベルである型の部分に目を通すますgeneric_level。


     let gen : typ -> unit = fun ty ->
       force_delayed_adjustments ();
       let rec loop ty =
         match repr ty with
         | TVar ({contents = Unbound (name,l)} as tvr)
           when l > !current_level -> tvr := Unbound (name,generic_level)
         | TArrow (ty1,ty2,ls) when ls.level_new > !current_level ->
           let ty1 = repr ty1 and ty2 = repr ty2 in
           loop ty1; loop ty2;
           let l = max (get_level ty1) (get_level ty2) in
           ls.level_old <- l; ls.level_new <- l   (* set the exact level upper bound *)
                   (*上限正確なレベルを設定します*)
         | _ -> ()
       in loop ty


型チェッカーのtypeof演算は型がチェックするときに、新しい領域に入る、同じままのlet式を。詳細については、ソースコードを参照してください。

私たちは、最適化された提示したsound_lazyの各一般化で全体のタイプの環境をスキャンして回避していない唯一のタイプの一般化アルゴリズムを。このアルゴリズムはまた、この統合は一定の時間がかかるように、自由型変数、各統一をチェック起こる避けることができます。このアルゴリズムは、時間とメモリを節約し、不要なタイプトラバーサルとコピーを排除します。二つのアイデアは自由型変数の型レベルに加えて、最適化の基礎となる。最初は私たちのタイプはそれでも見ずに含まれているかもしれないもののアイデアを与えるために、複合型にレベルを割り当てることです。第二の原則は、彼らが何か他のと一緒に、将来的に成し遂げることを期待して、高価なアクション（タイプトラバーサル）を遅らせている。問題に対処するのに十分な長さに延期された場合、換言すれば、それは離れて行く可能性があります。先延ばしは時々役立ちます。

#### 参考資料

sound_lazy.ml [18K] 

多くの例で、再び最適化されたtoyの型推論の完全なコード、

## Generalization with levels in OCaml
## 5. OCamlの中でレベルの一般化

このOCamlの内部構造セクションのタイプはOCamlの型検査中のレベルで効率的な一般化のために、アプリケーションの実装について説明します。次のセクションでは、レベルはローカル型と型チェックexistentialsのエスケープを防止するのに役立つ方法を示しています。

OCamlの中でタイプの一般化の背後にあるアイデアは、toyのアルゴリズムの形で、前のセクションで説明されてきたsound_eagerとsound_lazy。そのコードは、意図的に多くの場合、同じ関数名を使用して、OCamlの型チェッカーに似せて書かれています。OCamlの型検査を実装sound_eagerの から数の最適化とアルゴリズムsound_lazyを。OCamlははるかに複雑である：玩具コード内の統一はわずか数行を取るのに対し、OCamlの統一コードは、中ctype.ml、1634行になります。それにもかかわらず、toyのアルゴリズムを理解することはOCamlの型検査を解読するのに役立つはずです。

同様にsound_eagerのアルゴリズム、OCamlの型検査は、自由変数とチェックし、各統一にレベルの更新を発生しません。1は、コードからそれをはっきりと見ることができますCtype.unify_var。一方、のようsound_lazy参照- 、OCamlの型チェッカーは、変数を入力するだけではなく、すべてのタイプのレベルを割り当てtype_exprにtypes.mli。一つの理由は、（次のセクションで説明します）ローカル型のコンストラクタを脱出検出することである。また、のようにsound_lazy、generic_levelは定量化された型変数および定量化された変数（いわゆる`ジェネリック型を'）を含んでいてもよい種類を区別します。そのため、スキーマのインスタンス機能（Ctype.instanceとCtype.copyは）共有を向上させる、そのままそれを返す、タイプの非汎用パーツを横断し、コピーされません。での型変数generic_levelは同じように印刷され' ;として、他のレベルと_a」。私達のtoyのアルゴリズムのように、変更可能なグローバルCtype.current_levelは、新しく作成された型または型変数に割り当てられている現在のレベルを、（参照追跡Ctype.newtyとCtype.newvarを）。current_levelが 増加している（enter_def）と減少）（end_def。ほかにcurrent_levelもあるnongen_level、使用時にクラス定義を型チェックし、global_level型宣言中の型変数のために使用される。

型チェックのために非常に簡略化されたコード本体内をx = eは以下の通りである。

	let e_typed =
       enter_def ();
       let r = type_check env e_source in
       end_def (); 
       r
     in
     generalize e_typed.exp_type;
     let new_env = bind env x e_typed.exp_type in
     type_check new_env body_source

ここでは、e_sourceは抽象構文木、またはParsetree.expression表現のためにEとe_typedがあるTypedtree.expression、各ノードはその推論された型は、フィールドで注釈された抽象構文木exp_type。
このため、多くの場合、OCamlの型検査で見られ、全体的なタイプの一般化パターンは、ある

     let ty =
         enter_def ();
         let r = ... let tv = newvar() in ... (... tv ...)
         end_def ();
         r
     generalize ty

場合はテレビを前に、環境に存在していたもので統一されなかった（）enter_def、変数が一般化されます。コードは非常に私達のtoyのコードのようになります。

興味深いことに、レベルはローカル型宣言の領域規律を強制する、別の用途を持っている。

## 6. Type Regions
## 6. 型リージョン

OCamlの型検査では、型が宣言される前に、ローカルに導入された型は、より広い範囲に逃げないことを使用されていないことを確認することも型レベルに依存しています。統一は、割り当てに似て、両方のいたずらを容易にします。我々は、タイプレベルが領域ベースのメ​​モリ管理に関連している方法を見てきました。今回は、いない型変数ではなく型定数で - それはレベルがリソースの管理ミスを防止し、統一に手綱を助けることをしては驚くべきことではない。
OCamlは、SMLと違って、経由して、ローカルモジュール、またはローカルスコープで定義されたモジュールをサポートしているのletモジュール形式。ローカルモジュールは、型を宣言すること、さらには、このタイプの脱出を許すことができる、のように、

     let module M = struct type t = Foo let x = Foo end in M.x;;
     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
     Error: This `let module' expression has type M.t
     In this type, the locally bound module name M escapes its scope


このようなエスケープは、エラーとしてフラグ付けされなければならない。そうでなければ、式は型受信する山、MとMtは唯一の式の中の範囲に入ると。この問題は、Cの関数からの自動ローカル変数のアドレスを返すことに似ている。

     char * esc_res(void)
     {
       char str [] = "local string";
       return str;
     }

ローカルに宣言された型は、既存の型変数と結果の型を通じてだけでなく、統一によるものだけ逃げることができる。


     fun y -> let module M = struct type t = Foo let r = y Foo end in ();;
                                                           ^^^
     Error: This expression has type t but an expression was expected of type 'a
          The type constructor t would escape its scope


この種のエラーは、Cプログラマによく知られている。

     char * y = (char*)0;
     void esc_ext(void)
     {
       char str [] = "local string";
       y = str;
     }


でもまた局所ではなく、通常、最上位レベルでは、モジュールはタイプ逃げる問題を有していてもよい。ここでOCamlの型検査中のコメントから取られた例を示します。


     let x = ref []
     module M = struct type t let _ = (x : t list ref) end

モジュールMは、ローカル型の定義Tを。変数xは非ジェネリック型があります'_aリストrefを。タイプ属性は、原因となるXを前に定義され、T型の持っている、TリストREF：Xを。OCamlはこのようなエスケープはキャッチされていない手放すことはできません。どのような状況下での型コンストラクタのスコープはその宣言のスコープより広いことがあります。タイプレベルは型構成子のために、この領域のような規律を強化する。
OCamlの型検査は、すでに新たな領域に入ると（それを破壊するためのツールを提供し、タイプの一般化のために領域をサポートしbegin_defとend_def）、所有者の領域に型を関連付けること、そして統一の際に所有者の変更を追跡する。何が残っているのは、その宣言の時点で作成された領域に型コンストラクタを関連付けることである。その地域型コンストラクタの領域よりも広くなっているタイプで使用される場合、型コンストラクタは逃げることができる-つまり、型はその型のコンストラクタを長生き可能性がある場合。型コンストラクタの宣言はすべてその使用を支配する必要があります肯定的に、私たちは型コンストラクタの宣言の領域がその型のコンストラクタを持つ任意の型の領域よりも広く、プロパティを強制することを目指しています。

型領域は、地域のほんのネストの深さである正の数、型レベルで識別されます。各タイプは、フィールドがあるレベル その所有者領域のレベルを。幸いなことに、型コンストラクタにもタイプレベルの属性への予期しない方法があります。型コンストラクタ、データ構築、長期的な変数はOCamlのプログラム内で再定義することができる型は、変数が複数回リバウンドすることができ、再宣言することができます。OCamlはに依存している識別子（参照ident.mlを、同じ名前の別々に宣言された、または結合された出現を区別するために）。識別子は、名前とタイムスタンプ、正の数を持っています。グローバル変更可能Ident.currentstampは `現在の時刻を'保持し、新たな識別子が宣言または結合することにより、作成されたときにそれを進める。識別子のタイムスタンプは、このようにその結合の時間です。結合時間は型領域に識別子を関連付けるための自然な方法です。現在時刻が現在のレベルに設定される場合、新しい識別子が現在のレベルより小さくないそれらの結合時間を有する：電流型領域によって所有されたとおりに見なされる。タイプレベルの用語では、非エスケーププロパティは、型のレベルが型内の各型コンストラクタの結合時間以上であると述べている。

統一は、具体的には、自由型変数と統合-の割り当てに似ては-タイプの所有権を変更することができ、そしてそれに応じタイプ·レベルを更新する必要があります。非常に同じCtype.update_levelの機能は、したがって、非エスケーププロパティがまだ保持していることを確認することができます。

我々は今、ローカルモジュールをチェックするタイプのOCamlのコードを理解することができ、式が体内にモジュール名= MODLを聞かせてから、以下の抜粋、typecore.ml。

     | Pexp_letmodule(name, smodl, sbody) ->
         let ty = newvar() in
         (* remember original level *)
         (* 元のレベルを覚えている *)
         begin_def ();
         Ident.set_current_time ty.level;
         let context = Typetexp.narrow () in
         let modl = !type_module env smodl in
         let (id, new_env) = Env.enter_module name.txt modl.mod_type env in
         Ctype.init_def(Ident.current_time());
         Typetexp.widen context;
         let body = type_expect new_env sbody ty_expected in
         (* 元のレベルに戻る *)
         (* go back to original level *)
         end_def ();
         (* Check that the local types declared in modl don't escape
            through the return type of body
         *)
         (* MODLで宣言されたローカルの型が逃げていないことを確認してください
            体の戻り値の型を通じて
         *）

         begin try
           Ctype.unify_var new_env ty body.exp_type
         with Unify _ ->
           raise(Error(loc, Scoping_let_module(name.txt, body.exp_type)))
         end;
         re {
           exp_desc = Texp_letmodule(id, name, modl, body);
           exp_loc = loc; exp_extra = [];
           exp_type = ty;
           exp_env = env }

型変数TYは、後の式の推論された型を受け取るために作成されます。変数は、現在の領域内に作成されます。その後、新しい型領域によって、入力された）（begin_def、及び識別子、タイムスタンプクロックが新たに対応するように設定されるcurrent_level。（新しい識別子が作成される前に、タイムスタンプ時計は、高度な権利である。だからこそ、Ident.set_current_timeを受け取るty.levelをむしろインクリメントよりcurrent_level引数として。）ローカルモジュール内で宣言された任意のタイプのコンストラクタはそれゆえの結合時になりますcurrent_levelを以上である。Ctype.init_def（Ident.current_time（））型レベルは、ローカルモジュールの最後の識別子の結合時に設定します。そのため、型チェック、その後作成されたすべての新鮮なタイプ、ボディは、任意のローカルモジュールの型構成子の結合時間以上のレベルを持つことになります。統一は、どのレベルの更新が不変を維持することを見るだろう。最後に、との統一TY（地域、リコール、外にある一番最後のletモジュールの領域）は、戻り値の型を通って逃げるローカル型構成子のどれよりも、確認します。

尚、Typetexp.narrow（）とTypetexp.widenコンテキスト 上記のコードでは、ローカルモジュール内の型変数のための新しいコンテキストを確立します。だからこそだ


     fun (x:'a) -> let module M = struct let g (x:'a) = x end in M.g

推論された型を持つB - > 'B - '> 'ではなく' - >' - '。の2出現A '上記のコードでは、特殊タイプの変数です。周囲との型変数のローカルモジュールを共有なし。
存在型はかなりローカルモジュールで宣言された型と同様である：実際には、existentialsは、ファーストクラスのローカルモジュールで実現することができる。そのため、チェックその実存的パターンマッチング節は、同じテクニックを使用していますエスケープしない（または、開口部の）上でパターンマッチングによって作成された種類：参照Typecore.type_cases。

## 7.Discovery of levels
## 7.レベルの発見

博士号を操作するときディディエレミーはレベルに基づいてタイプの一般化アルゴリズムを発見した レコードとバリアントの型推論について。（ちなみに、彼は「レベル」のランクを呼び出し - ああ、「レベル」になりましたOCamlの型検査で使用される用語です。）彼はCamlの自体に書かれていたオリジナルのCaml（カテゴリ抽象機械語）に彼の記録の推論を試作とルのLispの上に走った。Camlの光はOCamlのおろか前にそれがあった。彼は長い時間がかかりました、これを頻繁Camlのを再コンパイルする必要がありました。彼が言うように、Camlのの型推論がボトルネックだった：``コンパイラコードの心臓部は、表現やパターンをコンパイルするための二つの相互再帰関数、一緒にコードの数百行あったが、確認型に約20分を取って！一人でこのファイルには、ブートストラップ·サイクルの異常な割合を取っていた。これはLaTeXのフォントを再コンパイルすることも永遠にかかる時間にあったので、私は我々はコーヒーブレイクの前にこのような重いタスクをスケジュールするために使用されたと思う - または他の方法でラウンド''型推論Camlの中にはいくつかの理由で遅かった。でも、定量化された変数のない部分の代わりに、共有することができます - まず、タイプスキーマのインスタンス化は、全種類の新しいコピーを作成します。そうすること推論の時間計算量を増加させる（私達の熱心なtoyのアルゴリズムのように）自由な型変数のすべての統一を確認し、各一般化で全体のタイプの環境をスキャンして発生します。
ディディエ·レミは、処理を高速化することを決議いたしました。彼は言う：

私は（構造的であること、通常のMLの種類そしてはるかに大きくなる傾向があり、）型チェックの記録と亜種のための私のプロトタイプを書いたときにそう、私は複雑さの面で密接な理論にとどまることは非常に慎重だった。

- 私は、パスの圧縮を実行すると発生しますチェックを延期---はO（nログn）のグラフ上の統一を実施し;
- 私は一般化/インスタンス化の間にそれを壊すことなく、全押しのタイプで導入された共有を保つ。
- 最後に、私は階層別タイプの一般化を導入しました。

この効率的な型推論アルゴリズムは（フランス語）レミの博士論文にし、1992年技術レポートに記載された。sound_lazyのアルゴリズムでは、以前、その主な特徴を表す、レミーのアルゴリズムの非常に単純なモデルであったと説明した。ザビエルリロイはCamlのライトで型レベルとレベルベースの一般化を実装しました。しかし、様々な理由のために、彼はに似たバージョンに実装sound_eagerを自由型変数の各バインディングにチェックを発生して、。
ディディエ·レミーは、グラフの面で、ランク、またはレベルを表示することを好む。我々は、各ノード上の抽象構文木の型注釈を追加する場合は、その数量詞に数量化された変数から共有タイプとエッジのエッジは、グラフを取得。型変数を定量化するであろうASTノードへのポインタ-遊離型変数のレベルは、デBruijnグラフレベルとして考えることができる。そのASTノードでなければなりませんのletHindley-Milnerシステムでは、ノード。2自由変数を統一すると、数量詞のノードがその束縛変数のすべての使用を支配することを不変に維持するために、レベルの調整を必要とするそれらの間の共有エッジが追加されます。（リコール、ノードのセットのためのグラフにおける支配VはノードであるDの各ノードへのルートからのすべてのパスように、Vは通過D）共有エッジを追加することはなくなった古い通過するパスを作成することができます支配、いわば、とによって支配さになるように、変数を逃がすのlet広いスコープを持つノード。

ランクのグラフィカルなビューが実り証明した。階層別の一般化は簡単に多型のフィールドを持つレコードのチェックを入力する拡張します。最終的には、このグラフィカルビューは、MLFにつながっている。バインダーを上げる - - 2ノード間の最小のランクの計算に類似しています''レミの2 MLF交渉は、以下のシステムを説明し、型チェックの際にランク調整のいくつかのアニメーションを表示するディディエ·レミーは、MLFの主な操作が''という発言。彼はまた、MLの型推論の制約ベースのプレゼンテーションのポイントからランクのビューを指し、''MLの型推論の本質''で説明した。

#### 参考資料

Camlの歴史
< http://caml.inria.fr/about/history.en.html >
``最初の実装''節では、元のCamlについて説明しています。

フランソワ·ポティエとディディエ·レミ : MLの型推論の本質 
種類とプログラミング言語で高度なトピックで（ベンジャミンC.ピアース、編集） 
、第10章、389-489ページ。MIT出版、2005。

ディディエ·レミー：種類でソート等式理論とML型システムの拡張 
研究報告1766、研究所国立·デ·ルシェルシュエン情報処理とAUTOMATIQUE、Rocquencourt、BP 105、78 153シェズネーセデックス、フランス、1992年 <ftp://ftp。 inria.fr / INRIA /プロジェクト/クリスタル/ Didier.Remy / EQ理論·オン·types.ps.gz>

ディディエ·レミー：MLFでの新しい外観
< http://cristal.inria.fr/~remy/mlf/portland.pdf >


ディディエ·レミー：みんな（ユーザー、実装、およびデザイナー）のための MLF 
< http://cristal.inria.fr/~remy/mlf/mlf-for-everyone.pdf >

デビッド・MCオールシーター：MLの型推論のための論理的なアルゴリズム
RTA'03学会、436-451ページ
< http://dl.acm.org/citation.cfm?id=1759182 >

デビッド・MCオールシーターはずっと後に再発見され、効率的に一般化されています。彼はまた、MLの型推論はほぼ最も実用的なプログラムのためのプログラムサイズに線形であることを示した。


ジョージ·クアン(George Kuan)とデビッド・マックィーン(David McAllester)：ランク付き型変数を用いた効率的なMLの型推論
MLワークショップ2007
<http://people.cs.uchicago.edu/〜gkuan/pubs/ml07-km.pdf>

論文は2レベルベースHindley-Milner推論アルゴリズムを比較しています:
このページで説明したように、他のラムダ·レベルに依存していながら、1つは、Letレベルを使用しています。論文は、両方のアルゴリズムのための抽象機械を開発し、そのいくつかの興味深い正式なプロパティについて説明します。ラムダ·レベルのアプローチは、SML / NJに使用しました。


ピーター・シストフト(Peter Sestoft)：プログラミング言語の概念 
コンピュータサイエンスのスプリンガー学部テキスト。XIV + 278ページ。2012年7月 <http://www.itu.dk/people/sestoft/plc/> 第6章では、（講義スライドと上記ページの例を参照）基本的なレミのアルゴリズムの簡単なバージョンsound_eagerについて説明している。

## 8.Creating fresh type variables
## 8.新鮮な型変数を作成する

OCamlの型検査は、新鮮な型の変数を作成するには二つの機能を提供します。このセクションでは、それらの間の違いを示しています。関数はで定義されているctype.ml次のシグネチャと、：

     newvar    : ?name:string -> unit -> type_exp
     newgenvar : ?name:string -> unit -> type_exp

どちらも、オプションの引数を取る？名前を変数に名前を付ける。名前は、自動的に他の方法で選択されます。

機能newvarは、一方current_levelで変数を作成しnewgenvarで作成しgeneric_level。コード内の

     let ty1 = newvar () in
     unify env ty1 some_type
     
     let ty2 = newgenvar () in
     unify env ty2 some_type

両方TY1およびTY2は、同じように動作します。type変数にバインドされますsome_type。以来current_levelが最も内側の生きている領域に対応し、some_typeのレベルが現在のレベル以下であること、などいずれの場合も変わりません。
違いは、（第二は、多くの場合に発生する、以下の2スニペットに現れるtypecore.ml）


     let ty1 = newvar () in
     let list_type = newgenty (Tconstr(p_list, [ty1])) in
     let texp = instance env list_type in
     unify env texp some_type
     
     let ty2 = newgenvar () in
     let list_type = newgenty (Tconstr(p_list, [ty2])) in
     let texp = instance env list_type in
     unify env texp some_type


関数インスタンスのコピータイプ-作成しTsubstの型がジェネリックである場合にのみ、正確には、ノードを。つまりにおいては、


     let ty = newvar () in instance env ty

インスタンスは恒等関数として機能します。しかし、中

     let ty = newgenvar () in instance env ty


インスタンス変数のコピー。そのため、上記の最初のスニペットで、統一最後に影響を与える可能性がありlist_typeをインスタンス化することによって、TY1を。list_typeは以来、おそらく第二のスニペットに影響を受けることができないの統一それのコピーに作用しTY2。

## 9.The true complexity of generalization
## 9.一般化の真の複雑さ

レット OCamlでは、一般化ははるかに複雑で、先ほどスケッチしたものを超えています。このセクションでは、一般化の真の複雑さに感謝を支援することです。
レット OCamlでは、式は一般的な形式を持っている


     let [rec] pattern = exp and pattern = exp ... in body

のlet式チェッカーtype_let -のコードの160行typecore.ml、パターンの型チェックをカウントしていないが-パターン式のペアのリスト、および再帰フラグを受け取ります。ここでは、そのコードの終わりです


     begin_def ();
     ...
     let exp_list =
      List.map2
        (fun (spat, sexp) (pat, slot) -> .... （* 式の型チェック *）
          type_expect exp_env sexp pat.pat_type)
        spat_sexp_list pat_slot_list in
     ...
     end_def();
     List.iter2
       (fun pat exp ->
          if not (is_nonexpansive exp) then
            iter_pattern (fun pat -> generalize_expansive env pat.pat_type) pat)
       pat_list exp_list;
     List.iter
       (fun pat -> iter_pattern (fun pat -> generalize pat.pat_type) pat)
       pat_list;
     (List.combine pat_list exp_list, new_env, unpacks)


私たちは、お馴染みのパターンを参照してください。

     begin_def(); ... newvar () ... end_def(); generalize

しかし、とのタイプの別のトラバーサルがあるgeneralize_expansiveは。例えば、それはアプリケーションであり、 -その機能はつまり、目に見える効果を有していてもよい、式が広大である場合にのみ呼び出される。機能Ctype.generalize_expansiveは 、引数横断type_expressionを、それが構築された型に遭遇するとき、Tconstr（P、引数）（リストタイプなどなど）、および横断しようとしている引数を、generalize_expansiveタイプの宣言小切手Pのためにその引数の分散。場合はargが共変である、generalize_expansiveは横断引数を上記の成分のレベルに設定current_levelをするgeneric_level。場合はargが共変ではありません（例えば、引数REFと配列型コンストラクタ）は、argに現在より上のレベルでのコンポーネントは次のように設定されてcurrent_level。その後の一般化は、そのままそれらのレベルのままになります。これは、いわゆるリラックス値制限をするための多相型を推論するための責任がある、どのように実装されるかである

     # let x = (fun y -> print_string "ok"; y) [];;
     ok
     val x : 'a list = []

ここで、xが構文的価値とその広大されないアプリケーションにバインドされています。その評価は確かに目に見える効果があります。そして、まだのタイプXがあるため、一般化されたリストの タイプは、その引数に共変である。SMLはなかったでしょう。リラックスした値の制限なしに、MetaOCamlはほとんど使用可能になります。例えば、

     let x = .<1 + .~(...)>.

式であるため、分類器は一般化することはできないので、X実行することはできません。

#### 参考資料

ジャック・ガリグ：値の制限を緩和する
FLOPS 2004, 196-213ページ

Last updated March 7, 2013

This site's top page is http://okmij.org/ftp/
