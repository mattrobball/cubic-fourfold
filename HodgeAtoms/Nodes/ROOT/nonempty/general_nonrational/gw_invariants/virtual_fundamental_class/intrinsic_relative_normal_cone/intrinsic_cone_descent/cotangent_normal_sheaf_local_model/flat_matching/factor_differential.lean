module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.factor_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.factor_point.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.differential_augmentation
public section
namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u
/-- On pulled differentials the canonical factorization computes the
projection by the change of rings adjoint on ordinary differentials. -/
theorem chartFactor_differential {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
    (p : RingedToposMorphism R S)
    {A : Sheaf J CommRingCat.{u+1}} (φ : A ⟶ R) (G : SheafOfModules.{u+1} (ringCatSheaf S)) :
    let B := (ringedInverseImage p.geometric).obj R
    let f : RingedToposMorphism R B := ⟨p.geometric, 𝟙 B⟩
    let g := ringedToposMorphismOfRingMap p.structureMap
    let e : RingedToposMorphism.Iso (f.comp g) p := ringedToposFactorizationIso p
    let α := (ringedInverseImage p.geometric).map φ
    let M := (sheafDifferentialPair φ).1
    let N := (sheafDifferentialPair α).1
    let adj := modulePullbackDirectImageAdjunction B S g
    ∀ (E : (modulePullback R B f).obj M ⟶ N)
      (k : (modulePullback B S g).obj N ⟶ G)
      {V : C} {U : D}
      (q : (p.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U))
      (x : R.obj.obj (op V)),
      let y := (sheafDifferentialPair φ).2.d x
      let z := (sheafDifferentialPair α).2.d (cotangentPulledBackRingSections p.geometric (𝟙 B) q x)
      let ψ := (modulePullbackTwoIso e).inv.app M ≫ (modulePullbackCompIso f g).hom.app M ≫
        (modulePullback B S g).map E ≫ k
      (E.val.app (op U)).hom (modulePullbackPointValue f M q y) = z →
      (ψ.val.app (op U)).hom (modulePullbackPointValue p M q y) =
        ((adj.homEquiv N G k).val.app (op U)).hom z := by
  dsimp only
  intro E k V U q x hE
  let f : RingedToposMorphism R ((ringedInverseImage p.geometric).obj R) := ⟨p.geometric, 𝟙 _⟩
  let u := ((sheafificationAdjunction K (Type (u+1))).unit.app (yoneda.obj U)).app (op U) (𝟙 U)
  have h := chartFactor_point p f (ringedToposMorphismOfRingMap p.structureMap)
    (ringedToposFactorizationIso p) E k (V := V) (U := U) q q u (chartFactor_alpha p q)
    ((sheafDifferentialPair φ).2.d x)
  have ht := modulePullback_homEquiv_tautological p.structureMap _ G k (U := U)
    ((E.val.app (op U)).hom (modulePullbackPointValue f _ q ((sheafDifferentialPair φ).2.d x)))
  refine h.trans (ht.symm.trans ?_)
  exact congrArg _ hE
end HodgeAtoms.Stack
