module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.Concepts.scheme_section_cotangent_pullback

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.Concepts

namespace HodgeAtoms.Stack

/-- The line at a marking pulls back in two stages to the marked line of the composite base change. -/
@[blueprint "HodgeAtoms.Stack.markedLinePullbackComp"]
theorem markedLinePullbackComp {S T U : Scheme.{0}} {n : ℕ}
    (P : PointedPrestableFamily S n) (i : Fin n) (v : U ⟶ T) (j : T ⟶ S) :
    let N : InvertibleSheaf S := ⟨gwMarkedSectionCotangentLine P.toBase (P.marking i),
      gwMarkedSectionCotangentLine_isInvertible_ofPointed P i⟩
    let Q := P.pullback (v ≫ j)
    Nonempty (((InvertibleSheaf.pullback v).obj ((InvertibleSheaf.pullback j).obj N)).obj ≅
      gwMarkedSectionCotangentLine Q.toBase (Q.marking i)) := by
  intro N Q
  let b := v ≫ j
  let f := pullback.fst P.toBase b
  have pf : IsPullback f Q.toBase P.toBase b := IsPullback.of_hasPullback _ _
  have hq : Q.marking i ≫ f = b ≫ P.marking i := P.pullback_marking_fst b i
  have hi := schemeSectionCotangentPullback_isIso_of_isPullback
    P.toBase (P.marking i) Q.toBase (Q.marking i) b f b pf.w hq pf
  rw [InvertibleSheaf.pullback_obj_obj, InvertibleSheaf.pullback_obj_obj]
  exact ⟨(Scheme.Modules.pullbackComp v j).app N.obj ≪≫ asIso
    (schemeSectionCotangentPullback P.toBase (P.marking i) Q.toBase (Q.marking i) b f b pf.w hq)⟩

end HodgeAtoms.Stack
