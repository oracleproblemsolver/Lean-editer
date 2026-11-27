LeanJ: 통신이 닿지 않는 곳에서도 스스로 증명을 확인하기 위해
> 모든 것이 평등하지 않은 사회에서, 교육만큼은 평등해야 합니다.
> 인터넷이 끊긴 곳에서 공부하는 사람도, 자신이 세운 명제가 참이라는 것을
> 다른 누구의 허락이나 서버 없이 스스로 확인할 수 있어야 합니다.
왜 만들었나
수학의 증명은 원래 종이와 연필만 있으면 되는 공부였습니다. 그런데 증명 보조기
(Lean 같은 도구)가 등장하면서 "내 증명이 맞는가"를 기계가 판정해 주는 시대가 됐고,
그 판정은 대개 다음 셋 중 하나를 요구합니다.
성능 좋은 PC와 수 GB의 설치 공간
안정적인 인터넷 연결 (웹 검사기 live.lean-lang.org, 라이브러리 내려받기)
그 도구가 돌아가는 운영체제
학교 전산실이 없는 곳, 데이터 요금이 부담되는 곳, 전파가 닿지 않는 곳,
그리고 휴대폰 한 대가 유일한 컴퓨터인 사람에게 이 셋은 그 자체로 높은 벽입니다.
LeanJ는 그 벽을 조금이라도 낮추려는 시도입니다. Lean 4의 핵심 구조를 순수 Java로
다시 구현해서, Java가 돌아가는 곳(PC, 안드로이드 휴대폰)이라면 인터넷 없이, 설치 없이
증명을 검사합니다. 안드로이드 앱에는 인터넷 권한조차 없습니다. 검사는 모두 기기 안에서 일어납니다.
무엇이 들어 있나
파일	설명
`LeanEditor.exe`	Windows용 편집기. Lean 4가 설치되어 있으면 진짜 Lean으로, 없고 Java만 있으면 LeanJ로 오프라인 검사합니다 (LeanJ 내장).
`leanj.jar`	LeanJ 단독 실행 파일. `java -jar leanj.jar` 로 편집기가 열립니다 (Windows / Mac / Linux).
`LeanJAndroid/`	안드로이드 앱 프로젝트 (Android Studio 로 열어서 빌드). 휴대폰 안에서 LeanJ가 돌아갑니다.
`LeanJ-source/`	LeanJ 전체 소스 (Java 약 9,900줄 + 프렐류드 500줄).
웹 편집기	브라우저용. 휴대폰 브라우저에서는 공식 Lean 웹 검사기로 넘겨 검사합니다 (인터넷 필요).
사용법
PC (Windows)
`LeanEditor.exe` 를 더블클릭합니다. 처음에는 "Windows의 PC 보호" 창이 뜰 수 있습니다. 추가 정보 → 실행을 누르세요.
`.lean` 파일을 exe 위로 끌어다 놓으면 그 파일이 열리고, 저장하면 원래 파일에 덮어씁니다.
검사 엔진은 자동으로 고릅니다.
Lean 4가 설치되어 있으면 진짜 Lean (Mathlib 포함 가능)
Java만 있으면 LeanJ (인터넷·설치 불필요)
둘 다 없으면 편집기 안의 Lean 설치 버튼
PC (Java만 있을 때, 운영체제 무관)
```
java -jar leanj.jar              # 편집기 열기
java -jar leanj.jar 파일.lean    # 해당 파일로 편집기 열기
java -cp leanj.jar leanj.Cli 파일.lean   # 명령줄 검사 (오류를 줄:열 형식으로 출력)
```
안드로이드
PC에서 Android Studio로 `LeanJAndroid` 폴더를 엽니다.
휴대폰을 USB로 연결하고 ▶ Run을 누르면 설치됩니다. 만든 APK 파일을 다른 휴대폰에 나눠 줄 수도 있습니다.
앱은 인터넷 권한 없이 동작합니다. Android 11 (API 30) 이상이 필요합니다.
편집기 화면
검사: 입력을 멈추면 자동으로 검사합니다. 오른쪽 패널에 다음 중 하나가 표시됩니다.
✓ 검증 통과: 오류도 `sorry`도 없음
△ 미완성: 오류는 없지만 `sorry`가 남음
✗ 검증 실패: 오류가 있음
증명 목표: 커서를 전술 위에 두면 그 위치의 목표(`⊢`)가 보입니다 (Lean의 infoview와 같은 방식).
유니코드 입력: `\\to` → `→`, `\\forall` → `∀`, `\\N` → `ℕ`. 휴대폰에서는 아래 기호 막대를 누르면 됩니다.
LeanJ는 어떻게 동작하나
Lean 4와 같은 구조를 따릅니다.
```
소스(.lean) → 파서 → 엘라보레이터(+전술) → 증명항 → 커널 재검사 → 환경
```
커널 (`Level`, `Expr`, `TypeChecker`, `Kernel`): 의존 타입 이론(CIC) 타입 검사기입니다.
우주 레벨(imax 포함)의 완전한 비교
β·δ·ζ·ι·η 환원, 구조체 η, 증명 무관성
귀납형 추가와 재귀자 자동 생성 (엄격한 양성 조건, 대형 소거 조건, K-유사 환원)
Nat 리터럴의 큰 수 계산 가속 (Lean 커널의 GMP 가속과 같은 방식)
모든 정리는 마지막에 커널이 처음부터 다시 검사합니다. 엘라보레이터나 전술에 버그가 있어도
틀린 증명이 통과하지 않도록 하는 것이 이 구조의 목적입니다 (Lean의 "작은 신뢰 기반" 원칙).
엘라보레이터 (`Elab`, `Meta`, `MatchCompiler`, `Frontend`): 사람이 쓴 문법을 커널의 항으로 바꿉니다.
메타변수와 단일화 (Miller 패턴, 1차 근사, 지연 할당, 우주 제약 미루기)
암시적 인자, 기대 타입 선전파, `fun` 인자 미루기, 점 표기(`h.symm`, `l.size`)
자동 암시적 변수(autoImplicit), 섹션 변수, 네임스페이스와 `open`
패턴 매칭을 재귀자로 컴파일하고, 구조적 재귀와 등식 보조정리 `f.eq\_n` 을 생성
고정 인덱스 → 파라미터 승격 (Eq를 Lean과 똑같이 선언 가능)
전술 (`Tactics`, `Simp`, `Arith`):
`intro` `exact` `apply` `refine` `constructor` `left` `right` `exists`/`use` `rfl` `exfalso` `assumption` `contradiction` `trivial`
`cases` `induction`(`generalizing`) `rcases` `obtain` `subst` `injection`
`rw`/`rwa` `simp`(`only`, `at`, `\[\*]`) `simp\_all` `simpa` `unfold` `push\_neg`
`have` `suffices` `show` `change` `specialize` `generalize` `revert` `clear` `by\_cases` `by\_contra` `funext`
`calc` `decide` `omega` `linarith` `ring` `norm\_num` `tauto` `exact?`
`·` `case` `next` `first` `try` `repeat` `all\_goals` `any\_goals` `<;>` `sorry`
`omega`, `ring`, `decide` 도 결과를 증명항으로 만들어 커널이 다시 검사합니다.
외부 판정을 믿고 넘어가는 부분은 없습니다.
프렐류드 (`Prelude.lean`): Lean 4의 `Init` 핵심 부분을 LeanJ 문법으로 다시 쓴 것입니다.
True, False, Eq, And, Or, Iff, Exists, Nat, Bool, List, Prod와 정리 146개(덧셈·곱셈의 교환·결합·분배, 순서, List 등)가 들어 있고,
전부 LeanJ 자신의 전술로 증명되어 커널이 검사합니다. 공리는 아래 넷뿐입니다.
`propext`
`funext` (Lean에서는 몫 타입으로 증명되는 정리이지만 LeanJ에서는 공리)
`Classical.em`
`sorryAx` (`sorry`용, 쓰면 경고)
실제 Lean과 대조한 결과
같은 테스트 파일을 Lean 4.15.0과 LeanJ로 검사했습니다.
항목	Lean 4.15	LeanJ
맞는 정리 (귀납, 패턴 매칭, calc, 존재 증명, 리스트 …)	통과	통과
`sorry` 사용	경고	경고 (같은 위치)
거짓 명제 `n + 1 = n` (`omega`)	실패	실패
증명이 덜 된 `rw`	unsolved goals `b + a = a`	같은 목표로 실패
`ring`, `by\_contra`	없음 (Mathlib 전술)	기본 제공
한계 (정직하게)
LeanJ는 Lean이 아닙니다. Lean의 핵심 구조를 따라 만든 부분집합 재구현입니다.
Mathlib이 없습니다. 기본 논리, Nat, List만 있습니다. `import Mathlib` 은 오류입니다.
지원하지 않는 기능
타입클래스 (연산자는 타입 이름으로 찾습니다: `+` → `Nat.add`)
`if-then-else`, `do` 표기, 문자열
상호 재귀·중첩 귀납형, well-founded 재귀
매크로, `notation`
재귀 정의는 구조적 재귀(`n+1 → n`)만 됩니다. `fib (n+2) = fib n + fib (n+1)` 같은 정의는 아직 안 됩니다.
`omega`/`linarith`/`ring`: Nat의 덧셈·상수 곱·곱셈 정규화와 가정의 선형 결합까지만 다룹니다. 뺄셈과 나눗셈은 다루지 못합니다.
메시지: 오류 메시지와 `simp` 의 동작이 Lean과 다를 수 있습니다. LeanJ에서 통과해도, 중요한 결과는 진짜 Lean으로 한 번 더 확인하세요.
검증 범위: LeanJ 자체는 형식 검증된 소프트웨어가 아닙니다. 커널(약 1,600줄)이 신뢰 기반이고, 이 부분에 버그가 있으면 틀린 증명이 통과할 수 있습니다.
아이폰은 지원하지 않습니다. iOS에서는 내려받은 Java 프로그램을 실행할 수 없습니다.
빌드·테스트 상태
안드로이드 APK는 이 작업 환경에서 빌드하지 못했습니다 (Android SDK를 내려받을 수 없었음). Android Studio에서 직접 빌드해야 하고, 첫 빌드 때 오류가 날 수 있습니다.
Windows exe는 교차 컴파일한 것이고, LeanJ 경로는 Linux에서 시험했습니다.
소스 구조 (`LeanJ-source/`)
파일	역할	줄 수
`Level.java` `Expr.java` `TypeChecker.java` `Kernel.java`	커널 (신뢰 기반)	약 1,600
`Lexer.java` `Parser.java` `Syntax.java`	토큰·구문 분석 (들여쓰기 규칙 포함)	약 1,300
`Meta.java` `Elab.java` `MatchCompiler.java` `Frontend.java`	엘라보레이터	약 2,900
`Tactics.java` `Simp.java` `Arith.java`	전술	약 3,300
`Pretty.java`	출력 (`∀`, `∃`, 중위 연산자, 목표 표시)	250
`Main.java` `Cli.java` `Server.java`	API, 명령줄, 편집기 서버	330
`Prelude.lean`	기본 라이브러리 (정리 146개)	500
직접 빌드하기
```
javac -encoding UTF-8 --release 17 -d out leanj/\*.java
cp leanj/Prelude.lean out/leanj/ \&\& cp editor.html out/leanj/
jar cfe leanj.jar leanj.Cli -C out .
```
앞으로 하고 싶은 것
`fib` 같은 정의를 위한 강한 재귀(brecOn)
타입클래스 기초 (정수 `Int`, 유리수)
아이폰용: Java를 WebAssembly로 옮겨 브라우저 안에서 오프라인 검사
교과서 한 권 분량의 연습문제를 프렐류드와 함께 묶어, 인터넷 없이 배우는 증명 교재로 만들기
---
증명은 누구에게나 똑같이 엄격합니다. 그렇다면 증명을 확인할 도구도
누구에게나 똑같이 주어져야 합니다. LeanJ는 그 생각에서 시작했습니다.
