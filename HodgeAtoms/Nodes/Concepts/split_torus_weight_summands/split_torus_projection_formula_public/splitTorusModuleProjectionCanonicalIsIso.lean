module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusModuleProjectionCanonicalIsIso.chart_monomial_sums
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.coproduct_on_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- A map out of `(∐ 𝟙) ⊗ H` whose components are `n i : H ⟶ N` is an isomorphism when the
maps `n i` exhibit `N` as a coproduct of copies of `H`. -/
private theorem isIso_of_sigmaDesc {C : Type*} [Category* C] [MonoidalCategory C]
    {I : Type*} (H N : C) [HasCoproduct (fun _ : I => 𝟙_ C)] [HasCoproduct (fun _ : I => H)]
    [HasCoproduct (fun _ : I => (tensorRight H).obj (𝟙_ C))]
    [PreservesColimit (Discrete.functor fun _ : I => 𝟙_ C) (tensorRight H)]
    (n : I → (H ⟶ N)) (m : (∐ fun _ : I => 𝟙_ C) ⊗ H ⟶ N)
    (hm : ∀ i, (Sigma.ι (fun _ : I => 𝟙_ C) i ▷ H) ≫ m = (λ_ H).hom ≫ n i)
    (hn : IsIso (Sigma.desc n)) : IsIso m := by
  have hc : HasCoproduct (fun _ : I => 𝟙_ C ⊗ H) :=
    inferInstanceAs (HasCoproduct (fun _ : I => (tensorRight H).obj (𝟙_ C)))
  have key : sigmaComparison (tensorRight H) (fun _ : I => 𝟙_ C) ≫ m =
      Limits.Sigma.map (fun _ : I => (λ_ H).hom) ≫ Sigma.desc n := by
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [ι_comp_sigmaComparison_assoc, Sigma.ι_map_assoc, Sigma.ι_desc]
    exact hm i
  have h₁ : IsIso (Limits.Sigma.map (fun _ : I => (λ_ H).hom)) :=
    ⟨Limits.Sigma.map (fun _ : I => (λ_ H).inv), Sigma.hom_ext _ _ fun i => by simp,
      Sigma.hom_ext _ _ fun i => by simp⟩
  have h : IsIso (sigmaComparison (tensorRight H) (fun _ : I => 𝟙_ C) ≫ m) := by
    rw [key]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ hn
  exact IsIso.of_isIso_comp_left (sigmaComparison (tensorRight H) (fun _ : I => 𝟙_ C)) m

/-- A map out of `(∐ 𝟙) ⊗ H` whose components are adjoint to the actions of the
scalars `τ i` on `L H` factors as the unit case tensored with `H`, followed by the
projection-formula map `R 𝟙 ⊗ H ⟶ R (L H)`. So it is an isomorphism when both are. -/
private theorem isIso_of_unit_and_projection {C : Type*} [Category* C] [MonoidalCategory C]
    {D : Type*} [Category* D] [MonoidalCategory D] {L : C ⥤ D} {R : D ⥤ C} [R.LaxMonoidal]
    (a : L ⊣ R) {I : Type*} [HasCoproduct (fun _ : I => 𝟙_ C)] (τ : I → (𝟙_ D ⟶ 𝟙_ D)) (H : C)
    [HasCoproduct (fun _ : I => (tensorRight H).obj (𝟙_ C))]
    [PreservesColimit (Discrete.functor fun _ : I => 𝟙_ C) (tensorRight H)]
    (m : (∐ fun _ : I => 𝟙_ C) ⊗ H ⟶ R.obj (L.obj H))
    (hm : ∀ i, (Sigma.ι (fun _ : I => 𝟙_ C) i ▷ H) ≫ m =
      (λ_ H).hom ≫ a.homEquiv H (L.obj H)
        ((λ_ (L.obj H)).inv ≫ (τ i ▷ L.obj H) ≫ (λ_ (L.obj H)).hom))
    (hunit : IsIso (Sigma.desc (fun i => Functor.LaxMonoidal.ε R ≫ R.map (τ i))))
    (hproj : IsIso ((R.obj (𝟙_ D) ◁ a.unit.app H) ≫
      Functor.LaxMonoidal.μ R (𝟙_ D) (L.obj H) ≫ R.map (λ_ (L.obj H)).hom)) :
    IsIso m := by
  have hτ : ∀ t : 𝟙_ D ⟶ 𝟙_ D,
      a.homEquiv H (L.obj H) ((λ_ (L.obj H)).inv ≫ (t ▷ L.obj H) ≫ (λ_ (L.obj H)).hom) =
        (λ_ H).inv ≫ ((Functor.LaxMonoidal.ε R ≫ R.map t) ▷ H) ≫
          (R.obj (𝟙_ D) ◁ a.unit.app H) ≫
            Functor.LaxMonoidal.μ R (𝟙_ D) (L.obj H) ≫ R.map (λ_ (L.obj H)).hom := by
    intro t
    rw [a.homEquiv_unit]
    dsimp only [Functor.comp_obj, Functor.id_obj]
    rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
      comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
      Functor.LaxMonoidal.left_unitality_inv_assoc, Functor.map_comp, Functor.map_comp]
  have key : m = (Sigma.desc (fun i => Functor.LaxMonoidal.ε R ≫ R.map (τ i)) ▷ H) ≫
      (R.obj (𝟙_ D) ◁ a.unit.app H) ≫
        Functor.LaxMonoidal.μ R (𝟙_ D) (L.obj H) ≫ R.map (λ_ (L.obj H)).hom := by
    refine (cancel_epi (sigmaComparison (tensorRight H) (fun _ : I => 𝟙_ C))).mp ?_
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [ι_comp_sigmaComparison_assoc, ι_comp_sigmaComparison_assoc]
    change (Sigma.ι (fun _ : I => 𝟙_ C) i ▷ H) ≫ m = (Sigma.ι (fun _ : I => 𝟙_ C) i ▷ H) ≫ _
    rw [hm i, hτ (τ i), Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Sigma.ι_comp_desc]
  rw [key]
  infer_instance

/-- The maps adjoint to multiplication by the Laurent monomials exhibit the direct image of `L H` as
a coproduct of copies of the quasi-coherent module `H`. -/
private theorem splitTorus_isIso_sigmaDesc {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (hP : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X Y).X)
    {L : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)) ⥤
      SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X Y).X.toSchPseudofunctor))}
    (a : L ⊣ Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism
      (groupSchemeActionProjectionPseudofunctor
        (splitTorusOver S (ULift.{u} (Fin r))).X Y) hY hP))
    (H : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)))
    (hH : H.IsQuasicoherent) :
    IsIso (Sigma.desc fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
      a.homEquiv H (L.obj H) ((λ_ (L.obj H)).inv ≫
        (splitTorusMonomialMultiplication Y i.down ▷ L.obj H) ≫ (λ_ (L.obj H)).hom)) :=
  isIso_sigmaDesc_of_sections _ _ _ (affineEtale_coversByProperty Y.X.toSchPseudofunctor)
    (splitTorus_chart_monomial_sum_bijective r Y hY hP a H hH)

/-- A map out of `𝒪_X[ℤ^r] ⊗ H` is an isomorphism when its components on the characters exhibit the
target as a coproduct of copies of `H`. -/
private theorem isIso_of_character_components (X : StackInGroupoids.{u}) (r : ℕ)
    (H N : DifferentialStackModules X) (n : TauCeti.SplitTorus.characterGroup (Fin r) → (H ⟶ N))
    (m : groupAlgebraSheaf X r ⊗ H ⟶ N)
    (hm : ∀ χ, (groupAlgebraCoordIncl X r χ ▷ H) ≫ m = (λ_ H).hom ≫ n χ)
    (hn : IsIso (Sigma.desc
      fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) => n i.down)) :
    IsIso m := by
  refine isIso_of_sigmaDesc H N _ m (fun i => ?_) hn
  have h := hm i.down
  rw [groupAlgebraCoordIncl_def] at h
  exact h

/-- For quasi-coherent `H`, every family `m` satisfying the character component
formula of `splitTorusModuleProjectionCanonicalMap_exists` has `m H` an
isomorphism: the canonical map `𝒪_Y[ℤ^r] ⊗ H ⟶ p_*(p^*H)` is an isomorphism. -/
@[blueprint "split_torus_module_projection_canonical_is_iso"]
theorem splitTorusModuleProjectionCanonicalIsIso {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X Y).X
    let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
    let p : StackInGroupoids.Hom P Y.X := groupSchemeActionProjectionPseudofunctor T.X Y
    let RX := structureSheafCommRing Y.X.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism p hY hP
    let L := dmModulePullback p hY hP
    let R := Sheaf.moduleDirectImage φ
    let a : L ⊣ R := dmModulePullbackAdj p hY hP
    ∀ m : ∀ H : DifferentialStackModules Y.X,
        groupAlgebraSheaf Y.X r ⊗ H ⟶ R.obj (L.obj H),
      (∀ (H : DifferentialStackModules Y.X)
          (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
        (groupAlgebraCoordIncl Y.X r χ ▷ H) ≫ m H =
          (λ_ H).hom ≫ a.homEquiv H (L.obj H)
            ((λ_ (L.obj H)).inv ≫ (splitTorusMonomialMultiplication Y χ ▷ L.obj H) ≫
              (λ_ (L.obj H)).hom)) →
      ∀ (H : DifferentialStackModules Y.X),
        (SheafOfModules.isQuasicoherent (ringCatSheaf RX)) H →
        IsIso (m H) := by
  refine fun m hm H hH => isIso_of_character_components Y.X r H _ _ (m H) (hm H) ?_
  exact splitTorus_isIso_sigmaDesc r Y hY _ (dmModulePullbackAdj _ hY _) H hH

end HodgeAtoms
