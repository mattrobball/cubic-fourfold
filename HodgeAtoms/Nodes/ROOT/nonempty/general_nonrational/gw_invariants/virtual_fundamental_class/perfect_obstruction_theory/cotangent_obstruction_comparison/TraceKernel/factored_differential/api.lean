module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.factored_generator_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.inverse_augmentation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R A : Sheaf J CommRingCat.{u + 1}} {S T A' P : Sheaf K CommRingCat.{u + 1}}

omit [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}] in
/-- The adjoint of an isomorphism transported along a new presentation
evaluates on corresponding sections by the original adjoint. -/
theorem traceKernel_adjunction_iso_value
    {W : SheafOfModules.{u+1} (ringCatSheaf S) ⥤ SheafOfModules.{u+1} (ringCatSheaf T)}
    {P : SheafOfModules.{u+1} (ringCatSheaf T) ⥤ SheafOfModules.{u+1} (ringCatSheaf S)}
    (adj : W ⊣ P)
    {M N : SheafOfModules.{u+1} (ringCatSheaf S)}
    {V : SheafOfModules.{u+1} (ringCatSheaf T)}
    (η : M ≅ N) (e : V ≅ W.obj M)
    (U : Dᵒᵖ) (x : M.val.obj U) (y : N.val.obj U) (h : η.hom.val.app U x = y) :
    ((adj.homEquiv _ _ ((W.mapIso η).symm ≪≫ e.symm).hom).val.app U).hom y =
      ((adj.homEquiv _ _ e.inv).val.app U).hom x := by
  have he : η.hom ≫ adj.homEquiv _ _ ((W.mapIso η).symm ≪≫ e.symm).hom =
      adj.homEquiv _ _ e.inv := by
    rw [← adj.homEquiv_naturality_left, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
      Functor.mapIso_inv, ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  subst y
  exact congrArg (fun k => (k.val.app U).hom x) he

variable [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]

open RingedToposMorphism in
/-- The factorization through an invertible inverse-image square identifies
the augmentation and the section values of the direct differential quotient. -/
theorem traceKernel_factored_differential
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf S))]
    (ψ : A ⟶ R) (φ : A' ⟶ S)
    (p : RingedToposMorphism R T)
    (c : (ringedInverseImage p.geometric).obj R ⟶ S)
    (β : S ⟶ T) (hβ : c ≫ β = p.structureMap)
    (a : (ringedInverseImage p.geometric).obj A ⟶ A') (b : A' ⟶ P)
    [IsIso a] [IsIso c]
    (hf : (ringedInverseImage p.geometric).map ψ ≫ c = a ≫ φ) :
    let f : RingedToposMorphism R S := ⟨p.geometric, c⟩
    let g := ringedToposMorphismOfRingMap β
    ∃ σ : RingedToposMorphism.Iso p (f.comp g),
      a ≫ b = (inverseImageTwoMorphismComparison σ.toGeometricIso).hom.app A ≫
        (inverseImageCompositionComparison f.geometric g.geometric).hom.app A ≫
        (ringedInverseImage g.geometric).map a ≫
          (inverseImageIdentityComparison K).hom.app A' ≫ b ∧
      let Ω := (sheafDifferentialPair ψ).1
      let e := (modulePullbackTwoIso σ).app Ω ≪≫ (modulePullbackCompIso f g).app Ω
      ∃ η : (modulePullback R S f).obj Ω ≅ (sheafDifferentialPair φ).1,
        (ringedToposTotalLeftPullback R S f).map
            (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique ψ).choose) ≫
          ringedToposSinglePullbackComparison f 0 Ω ≫
          (DerivedCategory.singleFunctor _ 0).map η.hom =
        ringedToposCotangentMap ψ φ ⟨p.geometric,c⟩ a hf ≫
          DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ).choose ∧
        ∀ {V : C} {U : D}
          (t : (p.geometric.L.obj
            ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U))
          (x : R.obj.obj (op V)),
          (((modulePullbackDirectImageAdjunction S T g).homEquiv _ _
            (((modulePullback S T g).mapIso η).symm ≪≫ e.symm).hom).val.app (op U)).hom
              ((sheafDifferentialPair φ).2.d (cotangentPulledBackRingSections p.geometric c t x)) =
            modulePullbackPointValue p Ω t ((sheafDifferentialPair ψ).2.d x) := by
  dsimp only
  have h := traceKernel_factored_generator p c β hβ a b
  have : IsIso (⟨p.geometric,c⟩ : RingedToposMorphism R S).structureMap := inferInstanceAs (IsIso c)
  refine h.elim fun σ hσ => ⟨σ,hσ.1,?_⟩
  refine (traceKernel_inverse_augmentation ψ φ ⟨p.geometric,c⟩ a hf).elim fun η hη => ⟨η,hη.1,?_⟩
  intro V U t x
  refine Eq.trans (traceKernel_adjunction_iso_value
    (modulePullbackDirectImageAdjunction S T (ringedToposMorphismOfRingMap β)) η
    ((modulePullbackTwoIso σ).app (sheafDifferentialPair ψ).1 ≪≫
      (modulePullbackCompIso ⟨p.geometric,c⟩ (ringedToposMorphismOfRingMap β)).app (sheafDifferentialPair ψ).1)
    (op U) _ _ (hη.2 V U t x)) ?_
  exact hσ.2 (sheafDifferentialPair ψ).1 t ((sheafDifferentialPair ψ).2.d x)

end HodgeAtoms.Stack
