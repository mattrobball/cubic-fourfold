module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.section_scalar
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.carrier_laws.face_laws
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.labelled_descent_unique
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.monomial_scaling
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

/-! # The cell of a quotient on the image of a weight projector -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- Multiplication by an endomorphism of the unit is natural. -/
theorem unitScaling_naturality {C : Type*} [Category* C] [MonoidalCategory C]
    (m : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    ((λ_ X).inv ≫ (m ▷ X) ≫ (λ_ X).hom) ≫ f = f ≫ (λ_ Y).inv ≫ (m ▷ Y) ≫ (λ_ Y).hom := by
  simp only [Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

/-- The formal computation behind the action of the cell of a quotient on a weight part. If a
linearization is multiplication by a scalar on the image of an endomorphism, then the cell
followed by the endomorphism and by the scalar is the endomorphism. If the linearization commutes
with the endomorphism, so does the cell. -/
theorem linearization_projector_square {C D : Type*} [Category* C] [Category* D]
    (L : C ⥤ D) {X M : C} (ε : X ≅ M) (l : L.obj M ≅ L.obj M) (f : X ⟶ X) (π : M ⟶ M)
    (hf : f = ε.hom ≫ π ≫ ε.inv) {U : D} (a : L.obj X ⟶ U) [IsIso a] (c g m : U ⟶ U)
    (h : L.map ε.hom ≫ l.hom ≫ L.map ε.inv ≫ a ≫ c = a) (hg : L.map f ≫ a = a ≫ g)
    (ν : L.obj M ⟶ L.obj M) (hm : a ≫ m = L.map ε.hom ≫ ν ≫ L.map ε.inv ≫ a)
    (h₁ : l.hom ≫ L.map π = L.map π ≫ ν) (h₂ : L.map π ≫ l.hom = l.hom ≫ L.map π) :
    c ≫ g ≫ m = g ∧ g ≫ c = c ≫ g := by
  let b : L.obj M ⟶ U := L.map ε.inv ≫ a
  have : IsIso b := inferInstance
  have ha : a = L.map ε.hom ≫ b := by
    rw [← Category.assoc, ← L.map_comp, ε.hom_inv_id, L.map_id, Category.id_comp]
  have hc : l.hom ≫ b ≫ c = b := by
    rw [← cancel_epi (L.map ε.hom), ← ha]
    simpa only [b, Category.assoc] using h
  have hg' : L.map π ≫ b = b ≫ g := by
    rw [← cancel_epi (L.map ε.hom), ← Category.assoc _ b g, ← ha, ← hg, hf]
    simp only [L.map_comp, b, Category.assoc]
  have hm' : b ≫ m = ν ≫ b := by
    rw [← cancel_epi (L.map ε.hom), ← Category.assoc, ← ha, hm]
  have key : b ≫ c = l.inv ≫ b := (Iso.eq_inv_comp l).mpr hc
  constructor
  · rw [← cancel_epi b, ← Category.assoc, key, Category.assoc, ← Category.assoc b g, ← hg',
      Category.assoc, hm', ← Category.assoc (L.map π), ← h₁, Category.assoc, Iso.inv_hom_id_assoc]
  · rw [← cancel_epi b, ← Category.assoc, ← hg', Category.assoc, key, ← Category.assoc b c, key,
      Category.assoc, ← hg', ← cancel_epi l.hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← h₂,
      Category.assoc, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false
set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

/-- Let a bundle on a quotient induce a linearization for the trivial action of a split torus on
the atlas. On the image of an endomorphism on which the linearization is multiplication by the
monomial of a character, the cell of the quotient is multiplication by the inverse of the
monomial, and it commutes with every endomorphism which commutes with the linearization. -/
theorem quotientCell_weightProjector {S : Scheme.{0}} {r : ℕ} (Y : StackOver S)
    {Q : StackInGroupoids.{0}} (t : StackInGroupoids.Hom Y.X Q) (hY : IsDeligneMumford Y.X)
    (hP : IsDeligneMumford
      (groupSchemeActionProduct (splitTorusOver S (ULift.{0} (Fin r))).X Y).X)
    (B : StackFiniteLocallyFreeModule Q) (M : DifferentialStackModules Y.X)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t B)) ≅ M) :
    let P := (groupSchemeActionProduct (splitTorusOver S (ULift.{0} (Fin r))).X Y).X
    let p : StackInGroupoids.Hom P Y.X :=
      groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{0} (Fin r))).X Y
    let L := dmModulePullback p hY hP
    ∀ (cell : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ p ≫ t)
      (l : L.obj M ≅ L.obj M) (_ : IsQuotientModuleLinearization t p p hY hP B M ε cell l)
      (χ : Fin r → ℤ) (π : M ⟶ M)
      (_ : l.hom ≫ L.map π = L.map π ≫ (λ_ (L.obj M)).inv ≫
        (splitTorusMonomialMultiplication Y χ ▷ L.obj M) ≫ (λ_ (L.obj M)).hom)
      (_ : L.map π ≫ l.hom = l.hom ≫ L.map π)
      (f : (stackFiniteLocallyFree_pullback t B).carrier ⟶
        (stackFiniteLocallyFree_pullback t B).carrier)
      (_ : (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map
        (stackFiniteLocallyFree_toEtaleMap f) = ε.hom ≫ π ≫ ε.inv),
      let c := stackModuleCellMap (W := P) (F := Y.X) (Z := Y.X) (X := Q) p t p t cell B
      let g := stackFiniteLocallyFree_pullbackMap p f
      g ≫ c = c ≫ g ∧
      ∀ (x : P.toSchPseudofunctor.CoGrothendieck)
        (m : (stackFiniteLocallyFree_pullback p
          (stackFiniteLocallyFree_pullback t B)).carrier.val.obj (op x)),
        gammaSmul' (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_pullback t B))
          (Scheme.Γ.map (show x.base ⟶ _ from x.fiber.fst.down.as).op (splitTorusMonomial S χ))
          (g.val.app (op x) (c.val.app (op x) m)) = g.val.app (op x) m := by
  intro P p L cell l h χ π h₁ h₂ f hf c g
  rw [isQuotientModuleLinearization_iff] at h
  obtain ⟨c', _, hc', h₃⟩ := h
  obtain rfl : c' = c := isStackModuleCellMap_unique p t p t cell B hc'
    (isStackModuleCellMap_stackModuleCellMap p t p t cell B)
  let X := stackFiniteLocallyFree_pullback t B
  let R := SheafOfModules.restrictScalars (structureSheafComparison P).hom
  let a : L.obj ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
        (stackFiniteLocallyFree_toEtale X)) ⟶
      R.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p X)) := by
    show (dmModulePullback p hY hP).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
          (stackFiniteLocallyFree_toEtale X)) ⟶
      R.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p X))
    unfold dmModulePullback
    exact stackFiniteLocallyFree_etalePullbackComparison p hY hP X
  have : IsIso a := by
    convert stackFiniteLocallyFree_etalePullbackComparison_iso p hY hP X using 2
    · exact dmModulePullback_def p hY hP
    · exact cast_heq (congrArg (fun F => F.obj
          ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
            (stackFiniteLocallyFree_toEtale X)) ⟶
          R.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p X)))
        (dmModulePullback_def p hY hP).symm)
        (stackFiniteLocallyFree_etalePullbackComparison p hY hP X)
  have hg : L.map ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map
        (stackFiniteLocallyFree_toEtaleMap f)) ≫ a =
      a ≫ R.map (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap p f)) := by
    convert stackFiniteLocallyFree_etalePullbackComparison_naturality p hY hP f using 2
    · exact congrArg (fun F => F.obj
          ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t B))))
        (dmModulePullback_def p hY hP)
    · exact congrArg (fun F => F.obj
          ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t B))))
        (dmModulePullback_def p hY hP)
    · exact congrArg (fun F => F.obj
          ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t B))))
        (dmModulePullback_def p hY hP)
    · show (dmModulePullback p hY hP).map _ ≍ _
      rw [dmModulePullback_def]
    · exact cast_heq (congrArg (fun F => F.obj
          ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
            (stackFiniteLocallyFree_toEtale X)) ⟶
          R.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p X)))
        (dmModulePullback_def p hY hP).symm)
        (stackFiniteLocallyFree_etalePullbackComparison p hY hP X)
    · exact congrArg (fun F => F.obj
          ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
            (stackFiniteLocallyFree_toEtale X)))
        (dmModulePullback_def p hY hP)
    · exact cast_heq (congrArg (fun F => F.obj
          ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
            (stackFiniteLocallyFree_toEtale X)) ⟶
          R.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p X)))
        (dmModulePullback_def p hY hP).symm)
        (stackFiniteLocallyFree_etalePullbackComparison p hY hP X)
  obtain ⟨mu, hmu, hmu'⟩ := exists_monomialScaling Y χ (stackFiniteLocallyFree_pullback p X)
  let ν (H : DifferentialStackModules P) : H ⟶ H :=
    (λ_ H).inv ≫ (splitTorusMonomialMultiplication Y χ ▷ H) ≫ (λ_ H).hom
  have hν {H H' : DifferentialStackModules P} (u : H ⟶ H') : ν H ≫ u = u ≫ ν H' :=
    unitScaling_naturality _ u
  have hm : a ≫ R.map (stackFiniteLocallyFree_toEtaleMap mu) =
      L.map ε.hom ≫ ν (L.obj M) ≫ L.map ε.inv ≫ a := by
    rw [hmu']
    refine (hν a).symm.trans ?_
    have h : L.map ε.hom ≫ L.map ε.inv = 𝟙 _ := by rw [← L.map_comp, ε.hom_inv_id, L.map_id]
    symm
    calc L.map ε.hom ≫ ν (L.obj M) ≫ L.map ε.inv ≫ a
        = L.map ε.hom ≫ ((L.map ε.inv ≫ a) ≫
            ν (R.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p X)))) :=
          congrArg _ (hν (L.map ε.inv ≫ a))
      _ = (L.map ε.hom ≫ L.map ε.inv ≫ a) ≫
            ν (R.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p X))) :=
          (Category.assoc _ _ _).symm
      _ = ((L.map ε.hom ≫ L.map ε.inv) ≫ a) ≫
            ν (R.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p X))) :=
          congrArg (· ≫ _) (Category.assoc _ _ _).symm
      _ = a ≫ ν (R.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p X))) := by
          rw [h, Category.id_comp]
      _ = ν (L.obj ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
            (stackFiniteLocallyFree_toEtale X))) ≫ a := (hν a).symm
  have h₃' : L.map ε.hom ≫ l.hom ≫ L.map ε.inv ≫ a ≫
      R.map (stackFiniteLocallyFree_toEtaleMap c) = a := by
    show (dmModulePullback p hY hP).map ε.hom ≫ l.hom ≫
        (dmModulePullback p hY hP).map ε.inv ≫ a ≫ R.map _ = a
    exact h₃
  obtain ⟨e₁, e₂⟩ := linearization_projector_square L ε l _ π hf a
    (R.map (stackFiniteLocallyFree_toEtaleMap c)) (R.map (stackFiniteLocallyFree_toEtaleMap g))
    (R.map (stackFiniteLocallyFree_toEtaleMap mu)) h₃' hg (ν (L.obj M)) hm h₁ h₂
  constructor
  · apply carrierMap_ext_of_etale hP
    rw [stackFiniteLocallyFree_toEtaleMap_comp, stackFiniteLocallyFree_toEtaleMap_comp]
    exact (R.map_comp _ _).trans (e₂.trans (R.map_comp _ _).symm)
  · have e : (c ≫ g) ≫ mu = g := by
      apply carrierMap_ext_of_etale hP
      rw [stackFiniteLocallyFree_toEtaleMap_comp, stackFiniteLocallyFree_toEtaleMap_comp]
      refine (R.map_comp _ _).trans ?_
      refine (congrArg (· ≫ R.map (stackFiniteLocallyFree_toEtaleMap mu)) (R.map_comp _ _)).trans ?_
      exact (Category.assoc _ _ _).trans e₁
    intro x m
    refine (hmu x _).symm.trans ?_
    exact congrArg (fun k => k.val.app (op x) m) e

end HodgeAtoms
