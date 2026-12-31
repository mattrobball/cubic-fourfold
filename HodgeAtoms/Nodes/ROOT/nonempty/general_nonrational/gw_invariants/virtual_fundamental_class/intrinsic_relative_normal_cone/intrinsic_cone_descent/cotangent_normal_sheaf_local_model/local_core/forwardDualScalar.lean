module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws
public section

set_option autoImplicit false

open CategoryTheory Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack.CotangentLocal

universe w

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {M M' : SheafOfModules.{w} (ringCatSheaf R)} {W : C}

theorem dualSectionScalarExt {S : Cᵒᵖ ⥤ RingCat.{w}} (i : (ringCatSheaf R).obj ≅ S)
    (r : (ringCatSheaf R).obj.obj (op W)) (x y : (SheafOfModules.dual M).val.obj (op W))
    (h : ∀ (V : C) (f : V ⟶ W) (s : M.val.obj (op V)),
      i.hom.app (op V) (evaluateSheafDualSection R M V s ((SheafOfModules.dual M).val.map f.op x)) =
        S.map f.op (i.hom.app (op W) r) *
        i.hom.app (op V) (evaluateSheafDualSection R M V s ((SheafOfModules.dual M).val.map f.op y))) :
    x = r • y := by
  refine evaluateSheafDualSection_ext x (r • y) ?_
  intro V f s
  rw [PresheafOfModules.map_smul]
  refine Eq.trans ?_ (evaluateSheafDualSection_smul (R := R) (M := M) (W := V)
    ((ringCatSheaf R).obj.map f.op r) s ((SheafOfModules.dual M).val.map f.op y)).symm
  apply (ConcreteCategory.bijective_of_isIso (i.hom.app (op V))).injective
  have hn : i.hom.app (op V) ((ringCatSheaf R).obj.map f.op r) =
      S.map f.op (i.hom.app (op W) r) := congrArg (fun k => k r) (i.hom.naturality f.op)
  rw [map_mul, hn]
  exact h V f s

end HodgeAtoms.Stack.CotangentLocal
