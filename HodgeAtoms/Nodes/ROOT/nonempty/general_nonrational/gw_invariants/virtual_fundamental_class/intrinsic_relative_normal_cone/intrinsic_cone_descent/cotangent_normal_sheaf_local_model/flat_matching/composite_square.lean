module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.composite_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.composite_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.module_pullback_point_value_iso
public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C D C' D' : Type (u+1)}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify J' AddCommGrpCat.{u+1}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify K' AddCommGrpCat.{u+1}] [K'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
  {R' : Sheaf J' CommRingCat.{u+1}} {S' : Sheaf K' CommRingCat.{u+1}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
open Opposite

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate a transported module comparison on a ring section by
checking its values on successive points on the other path. -/
theorem chartComposite_square
    {M : SheafOfModules.{u+1} (ringCatSheaf R)}
    {N : SheafOfModules.{u+1} (ringCatSheaf R')}
    (ψ : (modulePullback S S' g).obj ((modulePullback R S f).obj M) ⟶ (modulePullback R' S' f').obj N)
    (c : (modulePullback R R' h).obj M ⟶ N)
    (he : (modulePullbackCompIso h f').inv.app M ≫ (modulePullbackTwoIso e).inv.app M ≫
      (modulePullbackCompIso f g).hom.app M ≫ ψ = (modulePullback R' S' f').map c)
    (d : (sheafCompose K' (forget CommRingCat.{u+1})).obj
        ((ringedInverseImage g.geometric).obj S) ⟶
      (SheafOfModules.toSheaf _ ⋙ sheafCompose K' (forget AddCommGrpCat.{u+1})).obj
        ((modulePullback R' S' f').obj N))
    {V : C} (x : R.obj.obj (op V)) (m : M.val.obj (op V))
    (hd : ∀ (U : D) (W : D')
        (p : (f.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U))
        (q : (g.geometric.L.obj ((presheafToSheaf K (Type (u+1))).obj (yoneda.obj U))).obj.obj (op W)),
      d.hom.app (op W) (cotangentPulledBackRingSections g.geometric (𝟙 _) q
        (cotangentPulledBackRingSections f.geometric f.structureMap p x)) =
      (ψ.val.app (op W)).hom (modulePullbackPointValue g _ q (modulePullbackPointValue f M p m)))
    {U : C'} {W : D'}
    (p : (h.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U))
    (q : (f'.geometric.L.obj ((presheafToSheaf J' (Type (u+1))).obj (yoneda.obj U))).obj.obj (op W)) :
    d.hom.app (op W) (cotangentPulledBackRingSections f'.geometric
        (RingedToposMorphism.squareBaseRingMap h g f f' (ringedToposIsoSymm e)).1 q
        (cotangentPulledBackRingSections h.geometric (𝟙 _) p x)) =
      modulePullbackPointValue f' N q ((c.val.app (op U)).hom (modulePullbackPointValue h M p m)) := by
  obtain ⟨t, ht, ht'⟩ := chartComposite_ring f f' h g e x
  have hv := chartComposite_value f g ψ m (t ≫ d) (fun A B s r =>
    (congrArg (d.hom.app (op B)) (ht A B s r)).trans (hd A B s r))
  let Y := (presheafToSheaf J (Type (u+1))).obj (yoneda.obj V)
  let v := (f'.geometric.L.map (((sheafificationAdjunction J' (Type (u+1))).homEquiv _ _).symm
    (yonedaEquiv.symm p))).hom.app (op W) q
  let u₀ := (e.toGeometricIso.alpha.inv.app Y).hom.app (op W) v
  have hu : (e.toGeometricIso.alpha.hom.app Y).hom.app (op W) u₀ = v :=
    ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (e.toGeometricIso.alpha.inv_hom_id_app Y)) (op W)) v
  have h₂ := modulePullbackPointValue_twoIso_inv e M u₀ m
  rw [hu] at h₂
  refine (congrArg (d.hom.app (op W)) (ht' U W p q).symm).trans ((hv W u₀).trans ?_)
  rw [← modulePullbackPointValue_naturality f' c, ← he]
  exact congrArg (((modulePullbackCompIso f g).hom.app M ≫ ψ).val.app (op W)).hom
    (h₂.symm.trans (congrArg (((modulePullbackTwoIso e).inv.app M).val.app (op W)).hom
      (modulePullbackPointValue_compIso_inv h f' M p q m).symm))

end HodgeAtoms.Stack
