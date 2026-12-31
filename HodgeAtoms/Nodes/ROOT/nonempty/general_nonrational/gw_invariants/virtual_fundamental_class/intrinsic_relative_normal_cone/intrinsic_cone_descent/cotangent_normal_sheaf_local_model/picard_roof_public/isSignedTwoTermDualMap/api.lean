module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isSignedTwoTermDualMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isSignedTwoTermDualMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso

/-!
# Interface of the signed comparison of the dual two-term complex
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- The signed comparison of the two-term complex of the dual of `d` with the truncated derived dual
is the truncation of the signed dual map. -/
theorem isSignedTwoTermDualComparison_exists_map
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (vU : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G) :
    let EtU := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let FlU := SheafOfModules.{w} (ringCatSheaf (T.over V))
    let tFl := DerivedCategory.TStructure.t (C := FlU)
    let truncDual := tFl.truncGE 0 ⋙ tFl.truncLE 1
    let dEt := (Sheaf.moduleDirectImage vU).map dFl
    let conormal := DerivedCategory.Q.obj ((cochainDoubleFunctor EtU (-1)).obj (Arrow.mk dEt))
    let dualArrow := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map dFl.op)
    let dual := DerivedCategory.Q.obj ((cochainDoubleFunctor FlU 0).obj dualArrow)
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let RHom : (DerivedCategory.{w} FlU)ᵒᵖ ⥤ DerivedCategory.{w} FlU :=
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} EtU)ᵒᵖ ⥤ DerivedCategory.{w} FlU :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vU).op ⋙ RHom
    ∀ (signedDual : dual ≅ truncDual.obj (Dslice.obj (op conormal))),
      isSignedTwoTermDualComparison U V R T vU dFl signedDual →
      ∃ (δ : dual ⟶ truncDual.obj dual) (θ : dual ⟶ Dslice.obj (op conormal)),
        δ ≫ (tFl.truncLEι 1).app ((tFl.truncGE 0).obj dual) = (tFl.truncGEπ 0).app dual ∧
        signedDual.hom = δ ≫ truncDual.map θ ∧ isSignedTwoTermDualMap U V R T vU dFl θ := by
  intro EtU FlU tFl truncDual dEt conormal dualArrow dual RHom Dslice signedDual h
  delta isSignedTwoTermDualComparison at h
  obtain ⟨dualIso, counitChain, evalToRHom, dualTruncIso, h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  refine ⟨dualTruncIso.hom, _, h₅, h₆, ?_⟩
  delta isSignedTwoTermDualMap
  exact ⟨dualIso, counitChain, evalToRHom, h₀, h₁, h₂, h₃, h₄, rfl⟩

end HodgeAtoms.Stack
