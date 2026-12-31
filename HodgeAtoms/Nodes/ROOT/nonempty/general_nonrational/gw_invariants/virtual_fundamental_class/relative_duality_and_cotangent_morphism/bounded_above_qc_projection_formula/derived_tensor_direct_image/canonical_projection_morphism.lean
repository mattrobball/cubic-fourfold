module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

variable (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
variable (φ : RingedToposMorphism R S)
variable [instSheafPushforward :
  (SheafOfModules.pushforward
    ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app
        (ringCatSheaf S))).IsRightAdjoint]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
variable [(moduleDirectImage φ).Additive]

attribute [local instance]
  derived_monoidal_structure
  derived_symmetric_monoidal_tensor

/-- The canonical projection morphism

`γ_{φ,E,K₀} : Rφ_* E ⊗^L_R K₀ ⟶ Rφ_* (E ⊗^L_S Lφ^* K₀)`,

together with its naturality in `E` and in `K₀`.

`γ` is the image, under the hom bijection of `derivedPullbackDirectImageAdjunction`
(`ringedToposTotalLeftPullback` left adjoint to `unboundedTotalDirectImage`), of the
composite

`Lφ^* (Rφ_* E ⊗^L_R K₀) ⟶ Lφ^* Rφ_* E ⊗^L_S Lφ^* K₀ ⟶ E ⊗^L_S Lφ^* K₀`

whose first arrow is the inverse tensor comparison `(Functor.Monoidal.μIso Lφ^*).inv`
of `pullback_symmetric_monoidal` and whose second arrow is the derived counit at `E`
tensored with the identity on `Lφ^* K₀`. The derived tensor products are those of
`derived_symmetric_monoidal_tensor`.

That formula mentions only those canonical derived functors. It therefore does not
depend on a choice of flat-term K-flat resolution or of K-injective replacement.
Nothing here asserts that `γ` is an isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.canonical_projection_morphism"]
def canonicalProjectionMorphism :
    letI : (ringedToposTotalLeftPullback R S φ).Braided :=
      pullback_symmetric_monoidal R S φ
    let L := ringedToposTotalLeftPullback R S φ
    let Rφ := unboundedTotalDirectImage φ
    let adj := (derivedPullbackDirectImageAdjunction R S φ).derivedAdj
    let formula
        (E : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S)))
        (K0 : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) :
        Rφ.obj E ⊗ K0 ⟶ Rφ.obj (E ⊗ L.obj K0) :=
      adj.homEquiv (Rφ.obj E ⊗ K0) (E ⊗ L.obj K0)
        ((Functor.Monoidal.μIso L (Rφ.obj E) K0).inv ≫
          tensorHom (adj.counit.app E) (𝟙 (L.obj K0)))
    { gamma :
        ∀ (E : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S)))
          (K0 : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))),
          Rφ.obj E ⊗ K0 ⟶ Rφ.obj (E ⊗ L.obj K0) //
      gamma = formula ∧
      (∀ {E E' : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))}
          (f : E ⟶ E')
          (K0 : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))),
        gamma E K0 ≫ Rφ.map (tensorHom f (𝟙 (L.obj K0))) =
          tensorHom (Rφ.map f) (𝟙 K0) ≫ gamma E' K0) ∧
      (∀ (E : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S)))
          {K0 K0' : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
          (g : K0 ⟶ K0'),
        gamma E K0 ≫ Rφ.map (tensorHom (𝟙 E) (L.map g)) =
          tensorHom (𝟙 (Rφ.obj E)) g ≫ gamma E K0') } :=
  letI : (ringedToposTotalLeftPullback R S φ).Braided :=
    pullback_symmetric_monoidal R S φ
  let L := ringedToposTotalLeftPullback R S φ
  let Rφ := unboundedTotalDirectImage φ
  let adj := (derivedPullbackDirectImageAdjunction R S φ).derivedAdj
  let formula
      (E : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S)))
      (K0 : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) :
      Rφ.obj E ⊗ K0 ⟶ Rφ.obj (E ⊗ L.obj K0) :=
    adj.homEquiv (Rφ.obj E ⊗ K0) (E ⊗ L.obj K0)
      ((Functor.Monoidal.μIso L (Rφ.obj E) K0).inv ≫
        tensorHom (adj.counit.app E) (𝟙 (L.obj K0)))
  have naturality_E :
      ∀ {E E' : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))}
        (f : E ⟶ E')
        (K0 : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))),
        formula E K0 ≫ Rφ.map (tensorHom f (𝟙 (L.obj K0))) =
          tensorHom (Rφ.map f) (𝟙 K0) ≫ formula E' K0 := by
    intro E E' f K0
    rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_left]
    congr 1
    rw [Category.assoc]
    have hcounit :
        tensorHom (adj.counit.app E) (𝟙 (L.obj K0)) ≫ tensorHom f (𝟙 (L.obj K0)) =
          tensorHom (L.map (Rφ.map f)) (𝟙 (L.obj K0)) ≫
            tensorHom (adj.counit.app E') (𝟙 (L.obj K0)) := by
      have hnat : adj.counit.app E ≫ f =
          L.map (Rφ.map f) ≫ adj.counit.app E' := by
        rw [← Functor.id_map f, ← adj.counit.naturality f, Functor.comp_map, Functor.id_map]
      have hjoin :=
        (tensorHom_comp_tensorHom (adj.counit.app E) (𝟙 (L.obj K0)) f (𝟙 (L.obj K0)))
      have hsplit :=
        (tensorHom_comp_tensorHom (L.map (Rφ.map f)) (𝟙 (L.obj K0))
          (adj.counit.app E') (𝟙 (L.obj K0))).symm
      simp only [Category.id_comp, hnat] at hjoin hsplit
      exact hjoin.trans hsplit
    have hμ :
        (Functor.Monoidal.μIso L (Rφ.obj E) K0).inv ≫
            tensorHom (L.map (Rφ.map f)) (𝟙 (L.obj K0)) =
          L.map (tensorHom (Rφ.map f) (𝟙 K0)) ≫
            (Functor.Monoidal.μIso L (Rφ.obj E') K0).inv := by
      have hδ := Functor.OplaxMonoidal.δ_natural_left L (Rφ.map f) K0
      simpa only [Functor.Monoidal.μIso_inv, ← tensorHom_id] using hδ
    rw [hcounit, ← Category.assoc, hμ, Category.assoc]
  have naturality_K0 :
      ∀ (E : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S)))
        {K0 K0' : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
        (g : K0 ⟶ K0'),
        formula E K0 ≫ Rφ.map (tensorHom (𝟙 E) (L.map g)) =
          tensorHom (𝟙 (Rφ.obj E)) g ≫ formula E K0' := by
    intro E K0 K0' g
    rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_left]
    congr 1
    rw [Category.assoc]
    have hcounit :
        tensorHom (adj.counit.app E) (𝟙 (L.obj K0)) ≫ tensorHom (𝟙 E) (L.map g) =
          tensorHom (𝟙 (L.obj (Rφ.obj E))) (L.map g) ≫
            tensorHom (adj.counit.app E) (𝟙 (L.obj K0')) := by
      have hleft :=
        tensorHom_comp_tensorHom (adj.counit.app E) (𝟙 (L.obj K0)) (𝟙 E) (L.map g)
      have hright :=
        (tensorHom_comp_tensorHom (𝟙 (L.obj (Rφ.obj E))) (L.map g)
          (adj.counit.app E) (𝟙 (L.obj K0'))).symm
      simp only [Functor.id_obj, Category.comp_id, Category.id_comp] at hleft hright
      exact hleft.trans hright
    have hμ :
        (Functor.Monoidal.μIso L (Rφ.obj E) K0).inv ≫
            tensorHom (𝟙 (L.obj (Rφ.obj E))) (L.map g) =
          L.map (tensorHom (𝟙 (Rφ.obj E)) g) ≫
            (Functor.Monoidal.μIso L (Rφ.obj E) K0').inv := by
      have hδ := Functor.OplaxMonoidal.δ_natural_right L (Rφ.obj E) g
      simpa only [Functor.Monoidal.μIso_inv, ← id_tensorHom] using hδ
    rw [hcounit, ← Category.assoc, hμ, Category.assoc]
  ⟨formula, rfl, naturality_E, naturality_K0⟩

end CategoryTheory.Sheaf
