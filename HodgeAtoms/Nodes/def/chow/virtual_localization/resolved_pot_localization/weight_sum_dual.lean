module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.dual_tensor_carrier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c_pullback_map_helpers.stack_finite_locally_free_carrier_iso_of_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_sections
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».chow.torus_character_line.dual_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.dual_biprod
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj MonoidalCategory

namespace HodgeAtoms

universe u

/-- The dual of the zero Cartesian finite locally free module on a stack has zero
carrier. -/
theorem stackFiniteLocallyFree_dual_zero_carrierIso {Z : StackInGroupoids.{u}} :
    Nonempty ((stackFiniteLocallyFree_dual (stackFiniteLocallyFree_zero Z)).carrier ≅
      (stackFiniteLocallyFree_zero Z).carrier) := by
  have hz : ∀ {S : Scheme.{u}} (X : FiniteLocallyFreeSheaf S),
      CategoryTheory.Limits.IsZero X.obj → CategoryTheory.Limits.IsZero X := by
    intro S X hX
    refine ⟨fun Y => ⟨⟨0⟩, fun f => ?_⟩, fun Y => ⟨⟨0⟩, fun f => ?_⟩⟩
    · apply ObjectProperty.hom_ext
      exact hX.eq_of_src f.hom 0
    · apply ObjectProperty.hom_ext
      exact hX.eq_of_tgt f.hom 0
  have hmap : ∀ {S : Scheme.{u}} (X : FiniteLocallyFreeSheaf S),
      FiniteLocallyFreeSheaf.dualFunctor.map (0 : X ⟶ X).op = 0 := by
    intro S X
    have : MonoidalPreadditive S.Modules :=
      TauCeti.SheafOfModules.monoidalPreadditive (R := S.sheaf)
    apply ObjectProperty.hom_ext
    change (MonoidalClosed.pre (0 : X.obj ⟶ X.obj)).app (𝟙_ S.Modules) = 0
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_eq,
      MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp,
      MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
  have hzB : ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
      CategoryTheory.Limits.IsZero ((stackFiniteLocallyFree_zero Z).pullback y) :=
    fun y => hz _ (stackFiniteLocallyFree_zero_pullback_obj_isZero y)
  have hzA : ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
      CategoryTheory.Limits.IsZero ((stackFiniteLocallyFree_dual
        (stackFiniteLocallyFree_zero Z)).pullback y) := by
    intro y
    have hid : 𝟙 (FiniteLocallyFreeSheaf.dualFunctor.obj
        (op ((stackFiniteLocallyFree_zero Z).pullback y))) = 0 := by
      rw [← CategoryTheory.Functor.map_id, ← op_id, (hzB y).eq_of_src (𝟙 _) 0,
        hmap]
    have hFLF : CategoryTheory.Limits.IsZero
        (FiniteLocallyFreeSheaf.dualFunctor.obj
          (op ((stackFiniteLocallyFree_zero Z).pullback y))) := by
      refine ⟨fun Y => ⟨⟨0⟩, fun f => ?_⟩, fun Y => ⟨⟨0⟩, fun f => ?_⟩⟩
      · calc f = 𝟙 _ ≫ f := (Category.id_comp f).symm
          _ = 0 := by rw [hid]; exact Limits.zero_comp
      · calc f = f ≫ 𝟙 _ := (Category.comp_id f).symm
          _ = 0 := by rw [hid]; exact Limits.comp_zero
    exact hz _ ((Scheme.Modules.isFiniteLocallyFree y.base).ι.map_isZero hFLF)
  obtain ⟨e, -⟩ := stackFiniteLocallyFree_carrierIso_of_pullbackIso
    (M₀ := stackFiniteLocallyFree_dual (stackFiniteLocallyFree_zero Z))
    (M₁ := stackFiniteLocallyFree_zero Z)
    (fun y => (hzA y).iso (hzB y)) (by
      intro y' y f
      apply Iso.ext
      have : Unique (((FiniteLocallyFreeSheaf.pullback f.base).obj
            ((stackFiniteLocallyFree_dual (stackFiniteLocallyFree_zero Z)).pullback y)) ⟶
          (stackFiniteLocallyFree_zero Z).pullback y') :=
        Classical.choice ((hzB y').unique_from _)
      exact Subsingleton.elim _ _)
  exact ⟨e⟩

/-- A direct sum of Cartesian finite locally free modules respects isomorphisms of the
carriers of its summands. -/
theorem stackFiniteLocallyFree_biprod_carrierIso_of_carrierIso
    {Z : StackInGroupoids.{u}} {M M' N N' : StackFiniteLocallyFreeModule Z}
    (eM : Nonempty (M.carrier ≅ M'.carrier)) (eN : Nonempty (N.carrier ≅ N'.carrier)) :
    Nonempty ((stackFiniteLocallyFree_biprod M N).carrier ≅
      (stackFiniteLocallyFree_biprod M' N').carrier) := by
  obtain ⟨eM⟩ := eM
  obtain ⟨eN⟩ := eN
  obtain ⟨g, hg1, hg2⟩ := stackFiniteLocallyFree_biprod_exists_lift M' N'
    (stackFiniteLocallyFree_biprod_fst M N ≫ eM.hom)
    (stackFiniteLocallyFree_biprod_snd M N ≫ eN.hom)
  obtain ⟨h, hh1, hh2⟩ := stackFiniteLocallyFree_biprod_exists_lift M N
    (stackFiniteLocallyFree_biprod_fst M' N' ≫ eM.inv)
    (stackFiniteLocallyFree_biprod_snd M' N' ≫ eN.inv)
  refine ⟨{ hom := g, inv := h, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · apply stackFiniteLocallyFree_biprod_hom_ext
    · calc (g ≫ h) ≫ stackFiniteLocallyFree_biprod_fst M N
          = g ≫ (stackFiniteLocallyFree_biprod_fst M' N' ≫ eM.inv) := by
            rw [Category.assoc, hh1]
        _ = (g ≫ stackFiniteLocallyFree_biprod_fst M' N') ≫ eM.inv := by
            rw [Category.assoc]
        _ = (stackFiniteLocallyFree_biprod_fst M N ≫ eM.hom) ≫ eM.inv := by rw [hg1]
        _ = stackFiniteLocallyFree_biprod_fst M N := by
            rw [Category.assoc, eM.hom_inv_id, Category.comp_id]
        _ = 𝟙 _ ≫ stackFiniteLocallyFree_biprod_fst M N := by rw [Category.id_comp]
    · calc (g ≫ h) ≫ stackFiniteLocallyFree_biprod_snd M N
          = g ≫ (stackFiniteLocallyFree_biprod_snd M' N' ≫ eN.inv) := by
            rw [Category.assoc, hh2]
        _ = (g ≫ stackFiniteLocallyFree_biprod_snd M' N') ≫ eN.inv := by
            rw [Category.assoc]
        _ = (stackFiniteLocallyFree_biprod_snd M N ≫ eN.hom) ≫ eN.inv := by rw [hg2]
        _ = stackFiniteLocallyFree_biprod_snd M N := by
            rw [Category.assoc, eN.hom_inv_id, Category.comp_id]
        _ = 𝟙 _ ≫ stackFiniteLocallyFree_biprod_snd M N := by rw [Category.id_comp]
  · apply stackFiniteLocallyFree_biprod_hom_ext
    · calc (h ≫ g) ≫ stackFiniteLocallyFree_biprod_fst M' N'
          = h ≫ (stackFiniteLocallyFree_biprod_fst M N ≫ eM.hom) := by
            rw [Category.assoc, hg1]
        _ = (h ≫ stackFiniteLocallyFree_biprod_fst M N) ≫ eM.hom := by
            rw [Category.assoc]
        _ = (stackFiniteLocallyFree_biprod_fst M' N' ≫ eM.inv) ≫ eM.hom := by rw [hh1]
        _ = stackFiniteLocallyFree_biprod_fst M' N' := by
            rw [Category.assoc, eM.inv_hom_id, Category.comp_id]
        _ = 𝟙 _ ≫ stackFiniteLocallyFree_biprod_fst M' N' := by rw [Category.id_comp]
    · calc (h ≫ g) ≫ stackFiniteLocallyFree_biprod_snd M' N'
          = h ≫ (stackFiniteLocallyFree_biprod_snd M N ≫ eN.hom) := by
            rw [Category.assoc, hg2]
        _ = (h ≫ stackFiniteLocallyFree_biprod_snd M N) ≫ eN.hom := by
            rw [Category.assoc]
        _ = (stackFiniteLocallyFree_biprod_snd M' N' ≫ eN.inv) ≫ eN.hom := by rw [hh2]
        _ = stackFiniteLocallyFree_biprod_snd M' N' := by
            rw [Category.assoc, eN.inv_hom_id, Category.comp_id]
        _ = 𝟙 _ ≫ stackFiniteLocallyFree_biprod_snd M' N' := by rw [Category.id_comp]

/-- A tensor product of Cartesian finite locally free modules respects isomorphisms of
the carriers of its factors. -/
theorem stackFiniteLocallyFree_tensor_carrierIso_of_carrierIso
    {Z : StackInGroupoids.{u}} {M M' N N' : StackFiniteLocallyFreeModule Z}
    (eM : Nonempty (M.carrier ≅ M'.carrier)) (eN : Nonempty (N.carrier ≅ N'.carrier)) :
    Nonempty ((stackFiniteLocallyFree_tensor M N).carrier ≅
      (stackFiniteLocallyFree_tensor M' N').carrier) := by
  obtain ⟨eM⟩ := eM
  obtain ⟨eN⟩ := eN
  obtain ⟨φM, hM⟩ := stackFiniteLocallyFree_pullbackIso_of_carrier_iso eM
  obtain ⟨φN, hN⟩ := stackFiniteLocallyFree_pullbackIso_of_carrier_iso eN
  obtain ⟨e, -⟩ := stackFiniteLocallyFree_carrierIso_of_pullbackIso
    (M₀ := stackFiniteLocallyFree_tensor M N)
    (M₁ := stackFiniteLocallyFree_tensor M' N')
    (fun y => MonoidalCategory.tensorIso (φM y) (φN y)) (by
      intro y' y f
      have hpb := (stackProjectiveBundlePullbackTensorIso_mapIso_tensorIso f.base
        (φM y) (φN y)).symm
      have h1 : (FiniteLocallyFreeSheaf.pullback f.base).mapIso
            (MonoidalCategory.tensorIso (φM y) (φN y)) ≪≫
          stackProjectiveBundlePullbackTensorIso f.base (M'.pullback y)
            (N'.pullback y) =
        stackProjectiveBundlePullbackTensorIso f.base (M.pullback y)
            (N.pullback y) ≪≫
          ((FiniteLocallyFreeSheaf.pullback f.base).mapIso (φM y) ⊗ᵢ
            (FiniteLocallyFreeSheaf.pullback f.base).mapIso (φN y)) := by
        calc (FiniteLocallyFreeSheaf.pullback f.base).mapIso
              (MonoidalCategory.tensorIso (φM y) (φN y)) ≪≫
            stackProjectiveBundlePullbackTensorIso f.base (M'.pullback y)
              (N'.pullback y)
            = (stackProjectiveBundlePullbackTensorIso f.base (M.pullback y)
                (N.pullback y) ≪≫
              ((FiniteLocallyFreeSheaf.pullback f.base).mapIso (φM y) ⊗ᵢ
                (FiniteLocallyFreeSheaf.pullback f.base).mapIso (φN y)) ≪≫
              (stackProjectiveBundlePullbackTensorIso f.base (M'.pullback y)
                (N'.pullback y)).symm) ≪≫
              stackProjectiveBundlePullbackTensorIso f.base (M'.pullback y)
                (N'.pullback y) := by rw [hpb]
          _ = stackProjectiveBundlePullbackTensorIso f.base (M.pullback y)
                (N.pullback y) ≪≫
              ((FiniteLocallyFreeSheaf.pullback f.base).mapIso (φM y) ⊗ᵢ
                (FiniteLocallyFreeSheaf.pullback f.base).mapIso (φN y)) := by
              simp [Iso.trans_assoc]
      rw [stackFiniteLocallyFree_trans_tensor, stackFiniteLocallyFree_trans_tensor]
      calc (FiniteLocallyFreeSheaf.pullback f.base).mapIso
              (MonoidalCategory.tensorIso (φM y) (φN y)) ≪≫
            (stackProjectiveBundlePullbackTensorIso f.base (M'.pullback y)
              (N'.pullback y) ≪≫
              MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans M' f)
                (stackFiniteLocallyFree_trans N' f))
          = stackProjectiveBundlePullbackTensorIso f.base (M.pullback y)
              (N.pullback y) ≪≫
            (((FiniteLocallyFreeSheaf.pullback f.base).mapIso (φM y) ⊗ᵢ
              (FiniteLocallyFreeSheaf.pullback f.base).mapIso (φN y)) ≪≫
              MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans M' f)
                (stackFiniteLocallyFree_trans N' f)) := by
            rw [← Iso.trans_assoc, h1, Iso.trans_assoc]
        _ = stackProjectiveBundlePullbackTensorIso f.base (M.pullback y)
              (N.pullback y) ≪≫
            MonoidalCategory.tensorIso
              ((FiniteLocallyFreeSheaf.pullback f.base).mapIso (φM y) ≪≫
                stackFiniteLocallyFree_trans M' f)
              ((FiniteLocallyFreeSheaf.pullback f.base).mapIso (φN y) ≪≫
                stackFiniteLocallyFree_trans N' f) := by
            apply Iso.ext
            apply ObjectProperty.hom_ext
            simp [MonoidalCategory.tensorHom_comp_tensorHom]
        _ = (stackProjectiveBundlePullbackTensorIso f.base (M.pullback y)
              (N.pullback y) ≪≫
            MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans M f)
              (stackFiniteLocallyFree_trans N f)) ≪≫
            MonoidalCategory.tensorIso (φM y') (φN y') := by
            rw [hM f, hN f, Iso.trans_assoc]
            apply Iso.ext
            apply ObjectProperty.hom_ext
            simp [MonoidalCategory.tensorHom_comp_tensorHom])
  exact ⟨e⟩

/-- The dual of a sum of twists of one bundle by the lines of finitely many characters of a torus
of rank one is the sum of the twists of the dual bundle by the lines of the opposite
characters. -/
theorem movingWeightBundle_dual_carrierIso {k : Type} [Field k]
    (X : AffineEquivariantDMStack k 1) {Z : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) X.stack X.action).X Z)
    (l : List (Fin 1 →₀ ℤ)) (E : StackFiniteLocallyFreeModule Z) :
    Nonempty ((stackFiniteLocallyFree_dual (movingWeightBundle X p l fun _ => E)).carrier ≅
      (movingWeightBundle X p (l.map fun χ => -χ)
        fun _ => stackFiniteLocallyFree_dual E).carrier) := by
  obtain ⟨-, t, -, ht⟩ := stackActionQuotient_unit_isTwoCartesian
    (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) X.stack X.action
  have oneTwist : ∀ χ : Fin 1 →₀ ℤ,
      Nonempty ((stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor
          (stackFiniteLocallyFree_pullback p E)
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientForget
              (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) X.stack X.action).left
            (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin 1))).symm
              (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
                (-χ)))))).carrier ≅
        (stackFiniteLocallyFree_tensor
          (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual E))
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientForget
              (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) X.stack X.action).left
            (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin 1))).symm
              (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
                χ)))).carrier) := by
    intro χ
    obtain ⟨e1⟩ := stackFiniteLocallyFree_dual_tensor_pullback_carrierIso p
      (stackActionQuotientForget
        (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) X.stack X.action).left E
      (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin 1))).symm
        (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1)) (-χ)))
    obtain ⟨ed⟩ := torusCharacterLine_dual_carrierIso k t ht
      (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1)) (-χ))
    have e2 := stackFiniteLocallyFree_pullbackCarrierIso
      (stackActionQuotientForget
        (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) X.stack X.action).left ed
    have hchi : -(Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
        (-χ)) =
      Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1)) χ := by
      have h := Finsupp.embDomain_add
        (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1)) (-χ) χ
      rw [neg_add_cancel, Finsupp.embDomain_zero] at h
      rw [eq_neg_of_add_eq_zero_left h.symm, neg_neg]
    rw [hchi] at e2
    obtain ⟨e3⟩ := stackFiniteLocallyFree_tensor_carrierIso_of_carrierIso
      (M := stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual E))
      ⟨Iso.refl _⟩ ⟨e2⟩
    exact ⟨e1 ≪≫ e3⟩
  have key : ∀ l : List (Fin 1 →₀ ℤ),
      Nonempty ((stackFiniteLocallyFree_dual
          ((l.map fun a => stackFiniteLocallyFree_tensor
            (stackFiniteLocallyFree_pullback p E)
            (stackFiniteLocallyFree_pullback
              (stackActionQuotientForget
                (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) X.stack X.action).left
              (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin 1))).symm
                (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
                  (-a))))).foldr stackFiniteLocallyFree_biprod
            (stackFiniteLocallyFree_zero _))).carrier ≅
        (((l.map fun χ => -χ).map fun a => stackFiniteLocallyFree_tensor
            (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual E))
            (stackFiniteLocallyFree_pullback
              (stackActionQuotientForget
                (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) X.stack X.action).left
              (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin 1))).symm
                (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
                  (-a))))).foldr stackFiniteLocallyFree_biprod
            (stackFiniteLocallyFree_zero _)).carrier) := by
    intro l
    induction l with
    | nil =>
      simpa using stackFiniteLocallyFree_dual_zero_carrierIso
        (Z := (stackActionQuotient
          (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) X.stack X.action).X)
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, neg_neg]
      obtain ⟨e1⟩ := stackFiniteLocallyFree_dual_biprod_carrierIso _ _
      obtain ⟨e2⟩ := stackFiniteLocallyFree_biprod_carrierIso_of_carrierIso
        (oneTwist a) ih
      exact ⟨e1 ≪≫ e2⟩
  rw [movingWeightBundle_eq X p l (fun _ => E),
    movingWeightBundle_eq X p (l.map fun χ => -χ) (fun _ => stackFiniteLocallyFree_dual E)]
  have hmap1 : l.attach.map (fun χ => stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback p E)
        (stackFiniteLocallyFree_pullback
          (stackActionQuotientForget
            (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) X.stack X.action).left
          (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin 1))).symm
            (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
              (-χ.val))))) =
      l.map (fun a => stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback p E)
        (stackFiniteLocallyFree_pullback
          (stackActionQuotientForget
            (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) X.stack X.action).left
          (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin 1))).symm
            (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
              (-a))))) :=
    List.attach_map_val (l := l) (f := fun a => stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback p E)
        (stackFiniteLocallyFree_pullback
          (stackActionQuotientForget
            (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) X.stack X.action).left
          (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin 1))).symm
            (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
              (-a)))))
  have hmap2 : (l.map fun χ => -χ).attach.map (fun χ => stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual E))
        (stackFiniteLocallyFree_pullback
          (stackActionQuotientForget
            (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) X.stack X.action).left
          (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin 1))).symm
            (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
              (-χ.val))))) =
      (l.map fun χ => -χ).map (fun a => stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual E))
        (stackFiniteLocallyFree_pullback
          (stackActionQuotientForget
            (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) X.stack X.action).left
          (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin 1))).symm
            (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
              (-a))))) :=
    List.attach_map_val (l := l.map fun χ => -χ)
      (f := fun a => stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual E))
        (stackFiniteLocallyFree_pullback
          (stackActionQuotientForget
            (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) X.stack X.action).left
          (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin 1))).symm
            (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
              (-a)))))
  rw [hmap1, hmap2]
  exact key l

end HodgeAtoms


