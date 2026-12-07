import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_31079

abbrev N_adj : List (List ℕ) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27], [27, 28], [28, 29], [29, 30], [30, 31], [31, 32], [32, 33], [33, 34], [34, 35], [0, 35], [0, 1]]

def nV : Nat := 36
def sV : Nat := 0
def tV : Nat := 6
def allMask : Nat := 68719476735
def isDefMask : Nat := 68719476735
def basePacked : Nat := 69480443347149741447425888069965385364588157305716730665825498754273717133394431893192582800629534173755506703130422678704204819012675284725473030291332799341899650281174083648141521558571885929377541568638483000551543904267595055227607117361351523127067421139135912915930780573869488833835718128144545168877141941284233458222303220243366908076286467312472790637471589887874433030
def initDom : Nat := 682094244235082726075392112829033393936214911522541999874126807269533276506495795858039634666081530676370612850898387638278952602320117297549247855960801903091113355003881184265737368172767814743313410598208176319193083712311030016729168207054728063249098477150902271149559751984646745847183485419294922481536643115334814371211522425600425794984989275918213053896644868138095368042256007160

def getDom (dom v : Nat) : Nat := (dom >>> (v * nV)) &&& allMask
def baseRow (u : Nat) : Nat := (basePacked >>> (u * nV)) &&& allMask

def restrictDom (dom v keep : Nat) : Nat :=
  dom ^^^ (((getDom dom v &&& (allMask ^^^ (keep &&& allMask))) <<< (v * nV)))

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allBelow k f

def closedU (dom x u : Nat) : Bool :=
  !x.testBit u || ((baseRow u &&& x) != 0) ||
    (isDefMask.testBit u && (let du := getDom dom u; (du &&& x) == du))

def closed (dom x : Nat) : Bool := allBelow nV (closedU dom x)

def closedExcept (dom v x : Nat) : Bool :=
  allBelow nV (fun u => u == v || closedU dom x u)

inductive PTree
  | win (a b : Nat)
  | abs (v : Nat)
  | shr (v a b : Nat) (k : PTree)
  | spl (v m : Nat) (l r : PTree)

def check (dom : Nat) : PTree → Bool
  | .win a b =>
      a.testBit sV && b.testBit tV && ((a &&& b) == 0) && closed dom a && closed dom b
  | .abs v =>
      (v < nV) && isDefMask.testBit v && (getDom dom v == 0)
  | .shr v a b k =>
      (v < nV) && isDefMask.testBit v && a.testBit sV && b.testBit tV && ((a &&& b) == 0) &&
      if a.testBit v then
        closedExcept dom v a && closed dom b &&
          check (restrictDom dom v (allMask ^^^ (a &&& allMask))) k
      else
        b.testBit v && closed dom a && closedExcept dom v b &&
          check (restrictDom dom v (allMask ^^^ (b &&& allMask))) k
  | .spl v m l r =>
      (v < nV) && isDefMask.testBit v &&
      check (restrictDom dom v (m &&& allMask)) l &&
      check (restrictDom dom v (allMask ^^^ (m &&& allMask))) r

def proofTree : PTree :=
  (.shr 1 3 68719476732 (.shr 3 13 68719476722 (.shr 4 22906492181 45812984554 (.shr 5 53 68719476682 
  (.shr 7 68719476523 212 (.shr 9 68719475883 852 (.shr 11 68719473323 3412 (.shr 13 68719463083 13652 
  (.shr 15 68719422123 54612 (.shr 17 68719258283 218452 (.shr 19 68718602923 873812 (.shr 21 68715981483 3495252 
  (.shr 23 68705495723 13981012 (.shr 25 68663552683 55924052 (.shr 27 68495780523 223696212 (.shr 29 67824691883 894784852 
  (.shr 31 65140337323 3579139412 (.shr 33 54402919083 14316557652 (.shr 34 11453246123 22906492244 
  (.shr 34 45812984475 22906492256 (.shr 35 11453246123 57266230612 (.shr 1 22906492163 45812984552 
  (.shr 3 22906492173 45812984562 (.shr 4 22906492183 45812984552 (.shr 4 34359738389 28633115370 
  (.shr 5 22906492213 45812984522 (.shr 28 45812984363 357914068 (.shr 34 45812984363 22906492372 
  (.spl 29 178956960 (.shr 4 68003648799 715827936 (.shr 29 715827861 57266230634 (.shr 30 24338147989 44381328746 
  (.shr 32 28633115285 40086361450 (.shr 34 715827893 33643910464 (.shr 34 45812984469 22906492266 
  (.shr 5 45097156671 23264406336 (.shr 7 45097156799 23264406336 (.shr 28 7158278805 60487456106 
  (.shr 28 18969438869 49750037866 (.shr 3 715827765 68003648970 (.shr 7 22906492085 45812984650 
  (.shr 28 715827381 357914432 (.shr 34 715827381 33643910976 (.shr 3 68003649295 715827424 (.shr 9 45097157311 23264406848 
  (.shr 9 22906491573 45812985162 (.shr 28 715825845 357915968 (.shr 34 715825845 33643912512 (.shr 3 68003650575 715826016 
  (.shr 11 45097159359 23264408896 (.shr 11 22906489525 45812987210 (.shr 28 715819701 357922112 
  (.shr 34 715819701 33643918656 (.shr 3 68003655695 715820384 (.shr 13 45097167551 23264417088 (.shr 13 22906481333 45812995402 
  (.shr 28 715795125 357946688 (.shr 34 715795125 33643943232 (.shr 3 68003676175 715797856 (.shr 15 45097200319 23264449856 
  (.shr 15 22906448565 45813028170 (.shr 28 715696821 358044992 (.shr 34 715696821 33644041536 (.shr 3 68003758095 715707744 
  (.shr 17 45097331391 23264580928 (.shr 17 22906317493 45813159242 (.shr 28 715303605 358438208 
  (.shr 34 715303605 33644434752 (.shr 3 68004085775 715347296 (.shr 19 45097855679 23265105216 (.shr 19 22905793205 45813683530 
  (.shr 28 713730741 360011072 (.shr 34 713730741 33646007616 (.shr 3 68005396495 713905504 (.shr 21 45099952831 23267202368 
  (.shr 21 22903696053 45815780682 (.shr 28 707439285 366302528 (.shr 34 707439285 33652299072 (.shr 3 68010639375 708138336 
  (.shr 23 45108341439 23275590976 (.shr 23 22895307445 45824169290 (.shr 28 682273461 391468352 
  (.shr 34 682273461 33677464896 (.shr 3 68031610895 685069664 (.shr 25 45141895871 23309145408 (.shr 25 22861753013 45857723722 
  (.shr 34 581610165 33778128192 (.shr 3 34829500431 28510082368 (.shr 27 45276113599 23443363136 (.win 22727535285 45991941450))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 
  (.spl 34 11453245952 (.shr 4 31 34359738336 (.shr 32 28633115285 40086361450 (.shr 33 11453246101 57266230634 
  (.shr 5 34359738431 28633115456 (.shr 35 11453245995 57266230740 (.shr 3 34359738383 28633115456 
  (.spl 3 10737418304 (.shr 7 22906492085 45812984650 (.shr 5 22906492725 45812984010 (.shr 9 22906491573 45812985162 
  (.shr 5 22906494005 45812982602 (.shr 11 22906489525 45812987210 (.shr 5 22906499125 45812976970 
  (.shr 13 22906481333 45812995402 (.shr 5 22906519605 45812954442 (.shr 15 22906448565 45813028170 
  (.shr 5 22906601525 45812864330 (.shr 17 22906317493 45813159242 (.shr 5 22906929205 45812503882 
  (.shr 19 22905793205 45813683530 (.shr 5 22908239925 45811062090 (.shr 21 22903696053 45815780682 
  (.shr 5 22913482805 45805294922 (.shr 23 22895307445 45824169290 (.shr 5 22934454325 45782226250 
  (.shr 25 22861753013 45857723722 (.shr 27 22727535285 45991941450 (.shr 5 23018340405 45689951562 
  (.shr 5 23353884725 45320852810 (.shr 34 45097156671 23264406336 (.shr 29 35075566271 29348943168 
  (.shr 29 22190664373 46528812362 (.shr 32 10737418283 6442450900 (.shr 34 9305762475 25053975892 
  (.shr 3 41875931151 26664588608 (.shr 31 37223049919 31496426816 (.win 20043180725 48676296010)))))))))))))))))))))))))))))) 
  (.shr 31 65140337291 3579139444 (.shr 33 54402919051 14316557684 (.shr 35 11453246091 57266230644 
  (.spl 4 715827840 (.shr 30 24338147989 44381328746 (.shr 28 7158278805 60487456106 (.shr 28 18969438869 49750037866 
  (.shr 31 54402919061 14316557674 (.shr 29 65140337301 3579139434 (.shr 34 35075566271 29348943168 
  (.shr 7 45097156799 23264406336 (.spl 3 715816960 (.shr 9 22906491573 45812985162 (.shr 7 22906494133 45812982602 
  (.shr 11 22906489525 45812987210 (.shr 7 22906499253 45812976970 (.shr 13 22906481333 45812995402 
  (.shr 4 68003659541 715817162 (.shr 4 22906519573 45812954474 (.shr 13 28633104533 34359754602 
  (.shr 13 68003637941 715838794 (.shr 15 23264373397 45097211242 (.shr 28 715795115 357946708 (.shr 28 715816971 357924852 
  (.shr 34 715795115 33643943252 (.shr 34 715816971 33643921396 (.shr 35 715795115 68003681620 (.shr 35 715816971 68003659764 
  (.shr 1 22906519555 45812954472 (.shr 3 22906524941 45812951794 (.shr 15 22906448565 45813028170 
  (.shr 4 68003758101 715707754 (.shr 17 23264275093 45097375082 (.shr 28 715696811 358045012 (.shr 34 715696811 33644041556 
  (.shr 35 715696811 68003779924 (.shr 1 22906601475 45812864360 (.shr 3 22906623245 45812853490 
  (.shr 17 22906317493 45813159242 (.shr 4 68004085781 715347306 (.shr 19 23263881877 45098030442 
  (.shr 28 715303595 358438228 (.shr 34 715303595 33644434772 (.shr 35 715303595 68004173140 (.shr 1 22906929155 45812503912 
  (.shr 3 22907016461 45812460274 (.shr 19 22905793205 45813683530 (.shr 4 68005396501 713905514 
  (.shr 21 23262309013 45100651882 (.shr 28 713730731 360011092 (.shr 34 713730731 33646007636 (.shr 35 713730731 68005746004 
  (.shr 1 22908239875 45811062120 (.shr 3 22908589325 45810887410 (.shr 21 22903696053 45815780682 
  (.shr 4 68010639381 708138346 (.shr 23 23256017557 45111137642 (.shr 28 707439275 366302548 (.shr 34 707439275 33652299092 
  (.shr 35 707439275 68012037460 (.shr 1 22913482755 45805294952 (.shr 3 22914880781 45804595954 
  (.shr 23 22895307445 45824169290 (.shr 4 68031610901 685069674 (.shr 25 23230851733 45153080682 
  (.shr 28 682273451 391468372 (.shr 35 682273451 68037203284 (.shr 1 22934454275 45782226280 (.shr 3 22940046605 45779430130 
  (.shr 25 22861753013 45857723722 (.shr 4 68115496981 592794986 (.shr 27 23130188437 45320852842 
  (.shr 3 22727535285 45991941450 (.shr 34 34829500431 28510082368 (.win 581610175 33778128192))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 
  (.spl 34 715784192 (.shr 15 45097200319 23264449856 (.shr 17 23622101645 218480 (.shr 19 68718602891 873844 
  (.shr 21 68715981451 3495284 (.shr 23 68705495691 13981044 (.shr 25 68663552651 55924084 (.shr 27 68495780491 223696244 
  (.spl 17 45097200267 (.shr 34 45097331391 23264580928 (.shr 15 715696811 33644041556 (.shr 1 22906448525 45813028210 
  (.shr 4 45812809759 22906623296 (.shr 4 68003605141 715871594 (.shr 17 22906448515 218492 (.shr 17 174741 57266230634 
  (.shr 17 67645866005 894806730 (.shr 29 131095 1073610728 (.shr 35 715827875 68003648860 (.shr 35 22906448565 45813028160 (.win 131103 68719345632)))))))))))) 
  (.spl 19 45097331339 (.shr 34 45097855679 23265105216 (.shr 4 45812285471 22906885440 (.shr 19 67646433941 894784874 
  (.shr 4 68718602901 873834 (.shr 17 68004085781 715347306 (.shr 35 22906317493 45813159232 (.shr 35 524315 68718952416 
  (.shr 1 22906317475 45813159256 (.shr 1 22906317493 45813159234 (.shr 29 715827885 68003648850 (.win 715653143 68003823592))))))))))) 
  (.spl 27 34404477579 (.shr 34 34538695359 28812072256 (.shr 4 45634027551 22996014400 (.shr 27 67824691861 894784874 
  (.spl 34 134217728 (.shr 25 45141895871 23309145408 (.shr 25 581610175 33778128192 (.shr 4 67958909589 760567146 
  (.shr 1 22861752973 45857723762 (.shr 27 22861752963 223696252 (.shr 29 134217751 939524072 (.shr 35 715827875 68003648860 
  (.shr 35 22861753013 45857723712 (.win 134217759 68585258976))))))))) (.shr 4 45768245279 22928905536 
  (.shr 25 28498897557 34583434602 (.shr 25 67958909589 760567146 (.spl 34 33554432 (.shr 23 45108341439 23275590976 
  (.shr 23 682273451 33677464916 (.shr 4 67992464021 727012714 (.shr 1 22895307405 45824169330 (.shr 25 22895307395 55924092 
  (.shr 29 33554455 1040187368 (.shr 35 715827875 68003648860 (.shr 35 22895307445 45824169280 (.win 33554463 68685922272))))))))) 
  (.shr 4 45801799711 22912128320 (.shr 23 28599560853 34415662442 (.shr 23 67992464021 727012714 
  (.shr 15 45801843391 22912128320 (.spl 4 131072 (.shr 15 68003758101 715707754 (.shr 21 28624726677 34373719402 
  (.shr 1 22906448525 45813028210 (.shr 19 22905749533 45813705410 (.shr 21 22903652381 45815802562 (.win 28631018133 34363233642)))))) 
  (.spl 15 11010048 (.shr 34 715696811 33644041556 (.shr 35 715696811 68003779924 (.shr 1 22906623235 45812853448 
  (.spl 34 8388608 (.shr 21 45099952831 23267202368 (.shr 21 707439275 33652299092 (.shr 4 68000852629 718624106 
  (.shr 1 22903696013 45815780722 (.shr 23 22903696003 13981052 (.shr 29 8388631 1065353192 (.shr 35 715653143 68003823592 
  (.shr 17 22906317493 45813159232 (.shr 35 715303595 68004173140 (.shr 35 22903696053 45815780672 
  (.shr 19 713730731 68005746004 (.win 22905793215 45813683520)))))))))))) (.shr 4 45810188319 22908065088 
  (.shr 21 28624726677 34373719402 (.shr 21 68000852629 718624106 (.shr 4 68715981461 3495274 (.shr 19 68005396501 713905514 
  (.shr 35 22905793215 45813683520 (.shr 21 3495191 57265531592 (.shr 1 22903652381 45815802562 (.shr 1 22903696013 45815780722 
  (.shr 17 22906317493 45813159234 (.shr 35 2097181 68717379552 (.shr 1 22906929155 45812503912 (.win 22905793213 45813683522))))))))))))))))) 
  (.shr 1 22906448525 45813028210 (.shr 4 68003605141 715871594 (.shr 23 11228445 57266186946 (.shr 35 22906448565 45813028160 
  (.shr 29 715653143 68003823592 (.shr 4 8388631 1065353192 (.shr 21 28624726677 34373719402 (.shr 21 22903652381 45815802562 
  (.shr 21 67648487445 894806730 (.shr 4 68715981461 3495274 (.shr 19 3495191 57265531592 (.win 68005396501 713905514)))))))))))))))))))))))))) 
  (.shr 4 67824691861 894784874 (.shr 34 45634027551 22996014400 (.shr 21 45099952831 23267202368 
  (.shr 23 45108341439 23275590976 (.shr 25 45141895871 23309145408 (.shr 27 45276113599 23443363136 
  (.shr 1 22727535245 45991941490 (.shr 29 22727535235 894784892 (.shr 35 715653143 68003823592 (.shr 17 22906317493 45813159232 
  (.shr 35 715303595 68004173140 (.shr 19 22905793215 45813683520 (.shr 35 713730731 68005746004 
  (.shr 21 22903696053 45815780672 (.shr 35 707439275 68012037460 (.shr 23 22895307445 45824169280 
  (.shr 35 682273451 68037203284 (.shr 25 22861753013 45857723712 (.shr 35 22727535285 45991941440 (.win 581610175 68137866560)))))))))))))))))))))))))))))) 
  (.shr 4 45812940831 22906514240 (.shr 15 68003605141 715871594 (.shr 18 22906841749 45812634986 
  (.shr 20 22907890325 45811586410 (.shr 21 68000852629 718624106 (.shr 23 67992464021 727012714 
  (.shr 25 67958909589 760567146 (.shr 26 447392405 68272084330 (.shr 27 67824691861 894784874 (.shr 24 111848085 68607628650 
  (.shr 18 27962005 68686271850 (.shr 20 27962005 68687320426 (.shr 22 27962005 68691514730 (.shr 24 707439275 30758228 
  (.shr 25 28498897557 34583434602 (.shr 23 28599560853 34415662442 (.shr 21 28624726677 34373719402 
  (.shr 19 68715981461 3495274 (.shr 24 713730731 24466772 (.shr 17 68718602901 873834 (.shr 15 28632984213 34359956842 
  (.shr 24 715303595 22893908 (.shr 16 6990485 68711175530 (.shr 16 18524821 68700689770 (.shr 16 21408405 68698068330 
  (.shr 14 109205 68719367530 (.spl 13 45812940842 (.shr 4 22906519573 45812954474 (.shr 13 28633082517 34359793002 
  (.shr 34 34359749311 28633126208 (.shr 7 45812973759 22906497856 (.shr 12 27285 68719449450 (.shr 13 51539618453 14316557674 
  (.spl 9 22906491041 (.shr 1 22906491565 45812985170 (.shr 11 22906491555 3420 (.shr 13 68719463075 13660 
  (.shr 17 10915 251228 (.shr 35 22906317475 45813159256 (.shr 35 22906491573 45812985152 (.shr 7 22906492095 45812984640 (.win 10431 68719466304)))))))) 
  (.shr 4 22906493973 45812982634 (.shr 11 45812982427 3424 (.shr 12 45812982443 7508 (.shr 34 45812982443 22906494292 
  (.spl 11 22906487425 (.shr 3 22906489525 45812987210 (.shr 1 22906489485 45812987250 (.shr 13 68719463075 13660 
  (.shr 29 10915 1073730908 (.shr 35 715827875 68003648860 (.shr 7 22906492095 45812984640 (.shr 35 10431 68719466304 
  (.shr 4 68719463061 13674 (.shr 9 11453239999 57266236736 (.shr 9 28633112597 34359739370 (.shr 35 22906489525 45812987200 (.win 8895 68719467840)))))))))))) 
  (.shr 4 22906499093 45812977002 (.shr 11 68719463061 13674 (.shr 34 34359741119 28633118016 (.shr 5 45812983871 22906492736 
  (.shr 7 45812983999 22906492736 (.shr 3 22906492085 45812984650 (.shr 35 22906492095 45812984640 
  (.shr 9 823 57266230472 (.shr 9 68719473205 3530 (.shr 1 22906491565 45812985170 (.shr 17 22906317475 45813159256 
  (.shr 13 10915 251228 (.shr 11 68719463075 13660 (.shr 1 22906489485 45812987250 (.shr 1 68719475843 872 (.win 22906492093 45812984642)))))))))))))))))))))))))))) 
  (.shr 1 22906481293 45812995442 (.shr 4 68719422101 54634 (.shr 35 11453245471 57266231104 (.shr 9 22906503189 45812941802 
  (.shr 11 22906503189 45812944874 (.shr 15 22906481283 54652 (.shr 17 22906448515 218492 (.shr 35 174723 68719302012 
  (.shr 9 22906491573 45812985152 (.shr 35 22906481333 45812995392 (.shr 35 41643 68719435092 (.shr 11 22906489525 45812987200 (.win 35519 68719441216))))))))))))))))))))))))))))))))))))))))))))))))) 
  (.shr 29 27917287445 35433480170 (.shr 34 10737418267 23622320096 (.shr 35 10737418267 57982058464 
  (.spl 4 2147483648 (.shr 31 20043180693 48676296042 (.shr 34 37223049919 31496426816 (.shr 29 9305762475 25053975892 
  (.shr 1 22190664355 46528812376 (.win 22190664365 46528812370))))) (.shr 31 25769803797 38654705642 
  (.shr 35 8589934619 60129542112 (.shr 1 20043180707 48676296024 (.win 20043180717 48676296018))))))))))))))))))) 
  (.shr 4 45812984469 22906492266 (.shr 35 31 68719476704 (.shr 1 29 68719476706 (.shr 9 22906491565 45812985170 
  (.shr 29 22190664365 46528812370 (.shr 31 20043180717 48676296018 (.shr 3 22906493965 45812982610 
  (.shr 3 24696061965 43844457810 (.shr 3 30064771085 37938877778 (.shr 3 45812984501 22906492234 
  (.shr 5 22906492215 45812984520 (.shr 7 22906494125 45812982610 (.shr 7 45812984365 210 (.shr 9 24696062637 43844457810 
  (.shr 9 30064771757 37938877778 (.shr 9 45812981933 850 (.shr 11 25053973165 43665503570 (.shr 11 45812982413 3442 
  (.shr 13 25053964973 43665511762 (.shr 3 22906524941 45812951794 (.shr 13 45812976301 13650 (.shr 15 25053932205 43665544530 
  (.shr 3 22906623245 45812853490 (.shr 15 45812951693 54642 (.shr 17 25053801133 43665675602 (.shr 3 22907016461 45812460274 
  (.shr 17 45812853389 218482 (.shr 19 25053276845 43666199890 (.shr 3 22908589325 45810887410 (.shr 19 45812460173 873842 
  (.shr 21 25051179693 43668297042 (.shr 3 22914880781 45804595954 (.shr 21 45810887309 3495282 (.shr 23 25042791085 43676685650 
  (.shr 3 22940046605 45779430130 (.shr 23 45804595853 13981042 (.shr 25 25009236653 43710240082 
  (.shr 25 45779430029 55924082 (.shr 27 24875018925 43844457810 (.shr 27 30243728045 37938877778 
  (.shr 27 45678766765 223696210 (.shr 29 30780598957 37938877778 (.shr 29 34538695341 894784850 
  (.shr 31 35075564173 3579141490 (.shr 33 11453246125 57266230610 (.win 37223049901 14316557650))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def checkAll : Bool :=
  decide (sV < nV) && decide (tV < nV) && decide (allMask = 2 ^ nV - 1) &&
  allBelow nV (fun u => allBelow nV (fun w => !(baseRow u).testBit w || (N_adj.getD u []).elem w)) &&
  allBelow nV (fun v => !isDefMask.testBit v || decide ((N_adj.getD v []).length < 3)) &&
  allBelow nV (fun v => !isDefMask.testBit v ||
    allBelow nV (fun w => (w == v) || (N_adj.getD v []).elem w || (getDom initDom v).testBit w)) &&
  check initDom proofTree

theorem hCheckAll : checkAll = true := by decide +kernel

theorem allBelow_true : ∀ {k : Nat} {f : Nat → Bool}, allBelow k f = true → ∀ u < k, f u = true
  | 0, _, _, u, hu => absurd hu (Nat.not_lt_zero u)
  | _ + 1, _, h, u, hu =>
    let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    match Nat.lt_succ_iff_lt_or_eq.mp hu with
    | Or.inl hlt => allBelow_true h2 u hlt
    | Or.inr heq => heq ▸ h1

theorem hCheckParts :
    sV < nV ∧ tV < nV ∧ allMask = 2 ^ nV - 1 ∧
    allBelow nV (fun u => allBelow nV (fun w => !(baseRow u).testBit w || (N_adj.getD u []).elem w)) = true ∧
    allBelow nV (fun v => !isDefMask.testBit v || decide ((N_adj.getD v []).length < 3)) = true ∧
    allBelow nV (fun v => !isDefMask.testBit v ||
      allBelow nV (fun w => (w == v) || (N_adj.getD v []).elem w || (getDom initDom v).testBit w)) = true ∧
    check initDom proofTree = true := by
  have h := hCheckAll
  unfold checkAll at h
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h7⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h6⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h5⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h4⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h3⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3, h4, h5, h6, h7⟩

theorem testBit_allMask (w : Nat) : allMask.testBit w = decide (w < nV) := by
  rw [hCheckParts.2.2.1, Nat.testBit_two_pow_sub_one]

theorem testBit_getDom (dom v w : Nat) (hw : w < nV) :
    (getDom dom v).testBit w = dom.testBit (v * nV + w) := by
  rw [getDom, Nat.testBit_and, Nat.testBit_shiftRight, testBit_allMask, decide_eq_true hw, Bool.and_true]

theorem testBit_getDom_ge (dom v w : Nat) (hw : nV ≤ w) :
    (getDom dom v).testBit w = false := by
  rw [getDom, Nat.testBit_and, testBit_allMask, decide_eq_false (Nat.not_lt.mpr hw), Bool.and_false]

theorem testBit_baseRow_ge (u w : Nat) (hw : nV ≤ w) :
    (baseRow u).testBit w = false := by
  rw [baseRow, Nat.testBit_and, testBit_allMask, decide_eq_false (Nat.not_lt.mpr hw), Bool.and_false]

theorem testBit_restrictDom (dom v keep u w : Nat) (hw : w < nV) :
    (restrictDom dom v keep).testBit (u * nV + w) =
      if u = v then (dom.testBit (u * nV + w) && keep.testBit w) else dom.testBit (u * nV + w) := by
  unfold restrictDom
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases huv : u = v
  · rw [ite_eq_left_iff.mpr (fun h => absurd huv h)]
    subst huv
    rw [decide_eq_true (Nat.le_add_right _ _), Bool.true_and, Nat.add_sub_cancel_left,
      Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and,
      testBit_getDom dom u w hw, testBit_allMask w, decide_eq_true hw, Bool.and_true]
    cases dom.testBit (u * nV + w) <;> cases keep.testBit w <;> rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h huv)]
    have hzero : (decide (u * nV + w ≥ v * nV) &&
        (getDom dom v &&& (allMask ^^^ (keep &&& allMask))).testBit (u * nV + w - v * nV)) = false := by
      rcases Nat.lt_or_gt_of_ne huv with hlt | hgt
      · have h1 : ¬ (u * nV + w ≥ v * nV) := by
          have h2 : (u + 1) * nV ≤ v * nV := Nat.mul_le_mul_right nV hlt
          rw [Nat.add_mul, Nat.one_mul] at h2
          exact Nat.not_le.mpr (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hw _) h2)
        rw [decide_eq_false h1, Bool.false_and]
      · have h1 : nV ≤ u * nV + w - v * nV := by
          have h2 : (v + 1) * nV ≤ u * nV := Nat.mul_le_mul_right nV hgt
          rw [Nat.add_mul, Nat.one_mul] at h2
          exact Nat.le_sub_of_add_le (Nat.le_trans (by rw [Nat.add_comm]; exact h2) (Nat.le_add_right _ _))
        rw [Nat.testBit_and, testBit_getDom_ge dom v _ h1, Bool.false_and, Bool.and_false]
    rw [hzero, Bool.xor_false]

theorem exists_bit_base (u x : Nat) (hne : (baseRow u &&& x) ≠ 0) :
    ∃ w < nV, (baseRow u).testBit w = true ∧ x.testBit w = true := by
  by_contra h
  apply hne
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.zero_testBit, Nat.testBit_and]
  by_cases hw : w < nV
  · cases hb : (baseRow u).testBit w
    · rfl
    · cases hx : x.testBit w
      · rfl
      · exact False.elim (h ⟨w, hw, hb, hx⟩)
  · rw [testBit_baseRow_ge u w (Nat.not_lt.mp hw)]; rfl

theorem walk_of_step {M : List (List ℕ)} {x : Nat}
    (hStep : ∀ u < nV, x.testBit u = true → ∃ w, w < nV ∧ w ∈ M.getD u [] ∧ x.testBit w = true)
    (u0 : Nat) (hu0 : u0 < nV) (hx0 : x.testBit u0 = true) :
    ∃ p : Nat → Nat, p 0 = u0 ∧ ∀ i, p i < nV ∧ x.testBit (p i) = true ∧ p (i + 1) ∈ M.getD (p i) [] := by
  let f : {u : Nat // u < nV ∧ x.testBit u = true} → {u : Nat // u < nV ∧ x.testBit u = true} :=
    fun ⟨u, hu, hxu⟩ =>
      let h := hStep u hu hxu
      ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.2⟩
  let g : Nat → {u : Nat // u < nV ∧ x.testBit u = true} :=
    Nat.rec ⟨u0, hu0, hx0⟩ (fun _ cur => f cur)
  refine ⟨fun i => (g i).1, rfl, fun i => ⟨(g i).2.1, (g i).2.2, ?_⟩⟩
  exact (Classical.choose_spec (hStep (g i).1 (g i).2.1 (g i).2.2)).2.1

theorem win_of_steps {M : List (List ℕ)} {a b : Nat}
    (has : a.testBit sV = true) (hbt : b.testBit tV = true) (hdisj : (a &&& b) = 0)
    (hA : ∀ u < nV, a.testBit u = true → ∃ w, w < nV ∧ w ∈ M.getD u [] ∧ a.testBit w = true)
    (hB : ∀ u < nV, b.testBit u = true → ∃ w, w < nV ∧ w ∈ M.getD u [] ∧ b.testBit w = true) :
    ∃ p q : ℕ → ℕ, p 0 = sV ∧ q 0 = tV ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨p, hp0, hp⟩ := walk_of_step hA sV hCheckParts.1 has
  obtain ⟨q, hq0, hq⟩ := walk_of_step hB tV hCheckParts.2.1 hbt
  refine ⟨p, q, hp0, hq0, fun i => ⟨(hp i).2.2, (hq i).2.2⟩, fun i j heq => ?_⟩
  have h1 : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (hp i).2.1, heq, (hq j).2.1]; rfl
  rw [hdisj, Nat.zero_testBit] at h1
  exact Bool.false_ne_true h1

theorem step_of_closedU {M : List (List ℕ)} {extra : Nat → Nat} {dom x u : Nat}
    (hBase : ∀ u < nV, ∀ w < nV, (baseRow u).testBit w = true → w ∈ M.getD u [])
    (hExM : ∀ v < nV, isDefMask.testBit v = true → extra v < nV ∧ extra v ∈ M.getD v [])
    (hDom : ∀ v < nV, isDefMask.testBit v = true → dom.testBit (v * nV + extra v) = true)
    (hu : u < nV) (hxu : x.testBit u = true) (hc : closedU dom x u = true) :
    ∃ w, w < nV ∧ w ∈ M.getD u [] ∧ x.testBit w = true := by
  unfold closedU at hc
  rw [hxu] at hc
  rcases Bool.or_eq_true_iff.mp hc with h1 | h2
  · rw [Bool.not_true, Bool.false_or] at h1
    obtain ⟨w, hw, hbw, hxw⟩ := exists_bit_base u x (bne_iff_ne.mp h1)
    exact ⟨w, hw, hBase u hu w hw hbw, hxw⟩
  · rcases Bool.and_eq_true_iff.mp h2 with ⟨hdef, hsub⟩
    obtain ⟨hexlt, hexM⟩ := hExM u hu hdef
    have hbit : (getDom dom u).testBit (extra u) = true := by
      rw [testBit_getDom dom u (extra u) hexlt]
      exact hDom u hu hdef
    have hbit2 : (getDom dom u &&& x).testBit (extra u) = true := by
      rw [beq_iff_eq.mp hsub]; exact hbit
    rw [Nat.testBit_and, hbit, Bool.true_and] at hbit2
    exact ⟨extra u, hexlt, hexM, hbit2⟩

theorem dom_restrict_sub {extra : Nat → Nat} {dom v mask : Nat}
    (hExLt : ∀ u < nV, isDefMask.testBit u = true → extra u < nV)
    (hDom : ∀ u < nV, isDefMask.testBit u = true → dom.testBit (u * nV + extra u) = true)
    (hkv : mask.testBit (extra v) = true) :
    ∀ u < nV, isDefMask.testBit u = true → (restrictDom dom v mask).testBit (u * nV + extra u) = true := by
  intro u hu hdu
  rw [testBit_restrictDom dom v mask u (extra u) (hExLt u hu hdu)]
  by_cases huv : u = v
  · rw [ite_eq_left_iff.mpr (fun h => absurd huv h), hDom u hu hdu, huv, hkv]; rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h huv)]; exact hDom u hu hdu

theorem sound {M : List (List ℕ)} {extra : Nat → Nat}
    (hBase : ∀ u < nV, ∀ w < nV, (baseRow u).testBit w = true → w ∈ M.getD u [])
    (hExM : ∀ v < nV, isDefMask.testBit v = true → extra v < nV ∧ extra v ∈ M.getD v [])
    (dom : Nat) (tr : PTree)
    (hDom : ∀ v < nV, isDefMask.testBit v = true → dom.testBit (v * nV + extra v) = true)
    (hc : check dom tr = true) :
    ∃ p q : ℕ → ℕ, p 0 = sV ∧ q 0 = tV ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hExLt : ∀ u < nV, isDefMask.testBit u = true → extra u < nV :=
    fun u hu hd => (hExM u hu hd).1
  induction tr generalizing dom with
  | win a b =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hcb⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hca⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hdisj⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨has, hbt⟩
    exact win_of_steps has hbt (beq_iff_eq.mp hdisj)
      (fun u hu hxu => step_of_closedU hBase hExM hDom hu hxu (allBelow_true hca u hu))
      (fun u hu hxu => step_of_closedU hBase hExM hDom hu hxu (allBelow_true hcb u hu))
  | abs v =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hzero⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hv, hdef⟩
    have hv' := of_decide_eq_true hv
    have h1 : (getDom dom v).testBit (extra v) = true := by
      rw [testBit_getDom dom v (extra v) (hExLt v hv' hdef)]; exact hDom v hv' hdef
    rw [beq_iff_eq.mp hzero, Nat.zero_testBit] at h1
    exact absurd h1 Bool.false_ne_true
  | shr v a b k ih =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hbranch⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hdisj⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hbt⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, has⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hv, hdef⟩
    have hv' := of_decide_eq_true hv
    have hdisj' := beq_iff_eq.mp hdisj
    obtain ⟨hexlt, hexM⟩ := hExM v hv' hdef
    cases hav : a.testBit v
    · rw [hav] at hbranch
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨hbranch, hck⟩
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨hbranch, hceb⟩
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨_, hca⟩
      cases hbx : b.testBit (extra v)
      · apply ih (restrictDom dom v (allMask ^^^ (b &&& allMask))) _ hck
        exact dom_restrict_sub hExLt hDom (by
          rw [Nat.testBit_xor, Nat.testBit_and, testBit_allMask, decide_eq_true hexlt, hbx]; rfl)
      · refine win_of_steps has hbt hdisj'
          (fun u hu hxu => step_of_closedU hBase hExM hDom hu hxu (allBelow_true hca u hu)) ?_
        intro u hu hxu
        by_cases huv : u = v
        · rw [huv]; exact ⟨extra v, hexlt, hexM, hbx⟩
        · rcases Bool.or_eq_true_iff.mp (allBelow_true hceb u hu) with heq | hcu
          · exact absurd (beq_iff_eq.mp heq) huv
          · exact step_of_closedU hBase hExM hDom hu hxu hcu
    · rw [hav] at hbranch
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨hbranch, hck⟩
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨hcea, hcb⟩
      cases hax : a.testBit (extra v)
      · apply ih (restrictDom dom v (allMask ^^^ (a &&& allMask))) _ hck
        exact dom_restrict_sub hExLt hDom (by
          rw [Nat.testBit_xor, Nat.testBit_and, testBit_allMask, decide_eq_true hexlt, hax]; rfl)
      · refine win_of_steps has hbt hdisj' ?_
          (fun u hu hxu => step_of_closedU hBase hExM hDom hu hxu (allBelow_true hcb u hu))
        intro u hu hxu
        by_cases huv : u = v
        · rw [huv]; exact ⟨extra v, hexlt, hexM, hax⟩
        · rcases Bool.or_eq_true_iff.mp (allBelow_true hcea u hu) with heq | hcu
          · exact absurd (beq_iff_eq.mp heq) huv
          · exact step_of_closedU hBase hExM hDom hu hxu hcu
  | spl v m l r ihl ihr =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hcr⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hcl⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hv, hdef⟩
    have hv' := of_decide_eq_true hv
    have hexlt := hExLt v hv' hdef
    cases hmx : m.testBit (extra v)
    · apply ihr (restrictDom dom v (allMask ^^^ (m &&& allMask))) _ hcr
      exact dom_restrict_sub hExLt hDom (by
        rw [Nat.testBit_xor, Nat.testBit_and, testBit_allMask, decide_eq_true hexlt, hmx]; rfl)
    · apply ihl (restrictDom dom v (m &&& allMask)) _ hcl
      exact dom_restrict_sub hExLt hDom (by
        rw [Nat.testBit_and, testBit_allMask, decide_eq_true hexlt, hmx]; rfl)

theorem main (M : List (List ℕ)) (_hLen : M.length = nV)
    (hM : ∀ v : ℕ, v < nV →
      (∀ w ∈ N_adj.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < nV ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = sV ∧ q 0 = tV ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hBaseM : ∀ u < nV, ∀ w < nV, (baseRow u).testBit w = true → w ∈ M.getD u [] := by
    intro u hu w hw hbw
    have h1 := allBelow_true (allBelow_true hCheckParts.2.2.2.1 u hu) w hw
    rw [hbw, Bool.not_true, Bool.false_or] at h1
    exact (hM u hu).1 w (List.mem_of_elem_eq_true h1)
  have hEx : ∀ v < nV, isDefMask.testBit v = true →
      ∃ w, w < nV ∧ w ∈ M.getD v [] ∧ initDom.testBit (v * nV + w) = true := by
    intro v hv hdef
    have hlen : (N_adj.getD v []).length < 3 := by
      have h1 := allBelow_true hCheckParts.2.2.2.2.1 v hv
      rw [hdef, Bool.not_true, Bool.false_or] at h1
      exact of_decide_eq_true h1
    have hcard : (N_adj.getD v []).toFinset.card < 3 :=
      Nat.lt_of_le_of_lt (List.toFinset_card_le _) hlen
    have hnot : ¬ ((M.getD v []).toFinset ⊆ (N_adj.getD v []).toFinset) := by
      intro hsub
      exact Nat.not_lt.mpr (Nat.le_trans (hM v hv).2.2 (Finset.card_le_card hsub)) hcard
    have hexw : ∃ w, w ∈ (M.getD v []).toFinset ∧ w ∉ (N_adj.getD v []).toFinset := by
      by_contra hall
      apply hnot
      intro w hw
      by_contra hnw
      exact hall ⟨w, hw, hnw⟩
    obtain ⟨w, hwM, hwN⟩ := hexw
    rw [List.mem_toFinset] at hwM hwN
    obtain ⟨hwlt, hwne⟩ := (hM v hv).2.1 w hwM
    have hi := allBelow_true hCheckParts.2.2.2.2.2.1 v hv
    rw [hdef, Bool.not_true, Bool.false_or] at hi
    have hi2 := allBelow_true hi w hwlt
    have hne_b : (w == v) = false := beq_false_of_ne hwne
    have hel_b : (N_adj.getD v []).elem w = false := by
      cases hel : (N_adj.getD v []).elem w
      · rfl
      · exact absurd (List.mem_of_elem_eq_true hel) hwN
    rw [hne_b, hel_b, Bool.false_or, Bool.false_or, testBit_getDom initDom v w hwlt] at hi2
    exact ⟨w, hwlt, hwM, hi2⟩
  let extra : Nat → Nat := fun v =>
    if h : v < nV ∧ isDefMask.testBit v = true then Classical.choose (hEx v h.1 h.2) else 0
  have hExSpec : ∀ v < nV, isDefMask.testBit v = true →
      extra v < nV ∧ extra v ∈ M.getD v [] ∧ initDom.testBit (v * nV + extra v) = true := by
    intro v hv hdef
    have hsp := Classical.choose_spec (hEx v hv hdef)
    have heq : extra v = Classical.choose (hEx v hv hdef) := by
      dsimp only [extra]; split
      · rfl
      · exact absurd (And.intro hv hdef) ‹_›
    rw [heq]; exact hsp
  exact sound hBaseM (fun v hv hd => ⟨(hExSpec v hv hd).1, (hExSpec v hv hd).2.1⟩)
    initDom proofTree (fun v hv hd => (hExSpec v hv hd).2.2) hCheckParts.2.2.2.2.2.2

end PEqualNP.Outside.L_lib_31079

theorem PEqualNP.Outside.L_lib_31079 :
    let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27], [27, 28], [28, 29], [29, 30], [30, 31], [31, 32], [32, 33], [33, 34], [34, 35], [0, 35], [0, 1]]
    ∀ M : List (List ℕ), M.length = 36 →
      (∀ v : ℕ, v < 36 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 36 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro _ M hLen hM
  exact PEqualNP.Outside.L_lib_31079.main M hLen hM
