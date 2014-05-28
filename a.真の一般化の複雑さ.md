## a.The true complexity of generalization
## a.真の一般化の複雑さ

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
