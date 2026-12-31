module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_scalar
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_mono
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.is_groupoid
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections


local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X


open CategoryTheory.Bicategory
local notation "cm(" x ")" => CoGrothendieck.map x

variable {Q D B C : StackInGroupoids.{0}}
    {p : St[Q] ⟶ St[D]} {a : St[D] ⟶ St[B]} {g : St[D] ⟶ St[C]}
    {x : St[Q] ⟶ St[B]} {z : St[Q] ⟶ St[C]}
    {E : StackFiniteLocallyFreeModule Q}
    {r : ∀ R : CommRingCat.{0}, St[Q].obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤)}

/-- Change both legs of the comparison along the two given cells. -/
theorem bigJFixed_survivor_pull {Y Z : StackInGroupoids.{0}}
    (b : St[B] ⟶ St[Y]) (f : St[C] ⟶ St[Z])
    (d : x ≅ p ≫ a) (c : z ≅ p ≫ g)
    (L : StackFiniteLocallyFreeModule Y) (M : StackFiniteLocallyFreeModule Z)
    (e : E.carrier ≅ (stackFiniteLocallyFree_pullback (Z := Q) (x ≫ b) L).carrier)
    (l : (stackFiniteLocallyFree_pullback (Z := D) (g ≫ f) M).carrier ≅
         (stackFiniteLocallyFree_pullback (Z := D) (a ≫ b) L).carrier) :
    Nonempty (E.carrier ≅ (stackFiniteLocallyFree_pullback (Z := Q) (z ≫ f) M).carrier) := by
  obtain ⟨s⟩ := pullback_carrier_iso_of_modification (X := Q)
      (whiskerRightIso d b ≪≫ α_ p a b) L
  obtain ⟨t⟩ := pullback_carrier_iso_of_modification (X := Q)
      (whiskerRightIso c f ≪≫ α_ p g f) M
  exact ⟨e ≪≫ s.symm ≪≫ (stackFiniteLocallyFree_pullbackCompIso (W := Q) (Z := D) (Y := Y) p (a ≫ b) L).symm ≪≫
      stackFiniteLocallyFree_pullbackCarrierIso (W := Q) (Z := D) p l.symm ≪≫
      stackFiniteLocallyFree_pullbackCompIso (W := Q) (Z := D) (Y := Z) p (g ≫ f) M ≪≫ t⟩

/-- Transport both the underlying line and the loop scalar across an inclusion of families. -/
theorem bigJFixed_survivor_step {n k : ℕ} {i : Fin n} {j : Fin k}
    {b : St[B] ⟶ markedCurveStack n} {f : St[C] ⟶ markedCurveStack k}
    (m : MarkedFamilyContraction (X := D) i j (a ≫ b) (g ≫ f))
    (hm : ∀ {R : CommRingCat.{0}} (u : St[D].obj ⟨op (Spec R)⟩), Mono (m.map u))
    (d : x ≅ p ≫ a) (c : z ≅ p ≫ g) (η : p ≅ p) (v₁ : x ≅ x) (v : z ≅ z)
    (hd : d ≪≫ whiskerRightIso η a = v₁ ≪≫ d)
    (hc : c ≪≫ whiskerRightIso η g = v ≪≫ c)
    (h : BigJFixedSurvivor x v₁ b i E r) : BigJFixedSurvivor z v f j E r := by
  obtain ⟨hG,hS,L,hL,⟨e⟩,hs⟩ := (BigJFixedSurvivor_iff ..).mp h
  have hG' : IsGroupoidValued (markedCurveStack.{0} k) := fun T => markedCurveStack_isGroupoid k (op T)
  have hS' := markedCurveStack_isStack.{0} k
  obtain ⟨M,hM,_⟩ := prestableMarkedCotangentBundle j hG' hS'
  refine (BigJFixedSurvivor_iff ..).mpr ⟨hG',hS',M,hM,?_,?_⟩
  · obtain ⟨l⟩ := bigJFixed_survivor_iso m hm hL hM
    exact bigJFixed_survivor_pull (Q := Q) (D := D) (B := B) (C := C) (E := E)
      (Y := ⟨markedCurveStack n,hG,hS⟩) (Z := ⟨markedCurveStack k,hG',hS'⟩) b f d c L M e l
  intro R u
  have h₁ := bigJFixed_loop_component_scalar a d η v₁ hd b L (Spec R) u _ (hs R u)
  have h₂ := bigJFixed_loop_marked_mono m hm hL hM p η R u _ h₁
  refine bigJFixed_loop_scalar_conjugate c.symm (whiskerRightIso η g) v ?_ f M (Spec R) u _ ?_
  · apply Iso.ext
    have h' := congrArg Iso.hom hc
    simp only [Iso.trans_hom] at h'
    simp only [Iso.trans_hom,Iso.symm_hom]
    rw [← cancel_mono c.hom,Category.assoc,Category.assoc,← h',Iso.inv_hom_id_assoc,
      Iso.inv_hom_id,Category.comp_id]
  · have hh := (BigJFixedLoopScalar_iff ..).mp h₂
    refine (BigJFixedLoopScalar_iff ..).mpr ?_
    intro ω s
    let α := (CoGrothendieck.ι St[D] (Spec R)).map ((η.inv.as.app ⟨op (Spec R)⟩).toNatTrans.app u)
    have H : cm(f).map ω = cm(g ≫ f).map α :=
      (coGrothendieck_map_ι_map f (Spec R) _).trans
        (coGrothendieck_map_ι_map (g ≫ f) (Spec R) _).symm
    erw [H]
    exact hh s

/-- A mark on the left leg survives the binary gluing with its character. -/
theorem bigJFixed_survivor_left {n₁ n₂ k : ℕ}
    {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {b : St[B] ⟶ markedCurveStack n₁} {f : St[C] ⟶ markedCurveStack k}
    {Y : St[D] ⟶ markedCurveStack n₂}
    (H : OneNodeCurveCutGluing i₁ i₂ e (a ≫ b) Y (g ≫ f))
    (d : x ≅ p ≫ a) (c : z ≅ p ≫ g) (η : p ≅ p) (v₁ : x ≅ x) (v : z ≅ z)
    (hd : d ≪≫ whiskerRightIso η a = v₁ ≪≫ d)
    (hc : c ≪≫ whiskerRightIso η g = v ≪≫ c)
    (j : {j // j ≠ i₁}) (h : BigJFixedSurvivor x v₁ b j.val E r) :
    BigJFixedSurvivor z v f (e (.inl j)) E r := by
  refine bigJFixed_survivor_step ?_ ?_ d c η v₁ v hd hc h
  · exact { map := fun u => (H.glue ⟨_,u⟩).left.left.hom
            «over» := fun u => congrArg InducedCategory.Hom.hom (H.glue ⟨_,u⟩).left.w
            mark := fun u => congrArg InducedCategory.Hom.hom ((H.glue ⟨_,u⟩).left_mark j)
            natural := fun _ _ t => H.left_comm t }
  · exact fun u => (H.glue ⟨_,u⟩).mono_legs.1

/-- A mark on the right leg survives the binary gluing with its character. -/
theorem bigJFixed_survivor_right {n₁ n₂ k : ℕ}
    {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {b : St[B] ⟶ markedCurveStack n₂} {f : St[C] ⟶ markedCurveStack k}
    {Y : St[D] ⟶ markedCurveStack n₁}
    (H : OneNodeCurveCutGluing i₁ i₂ e Y (a ≫ b) (g ≫ f))
    (d : x ≅ p ≫ a) (c : z ≅ p ≫ g) (η : p ≅ p) (v₁ : x ≅ x) (v : z ≅ z)
    (hd : d ≪≫ whiskerRightIso η a = v₁ ≪≫ d)
    (hc : c ≪≫ whiskerRightIso η g = v ≪≫ c)
    (j : {j // j ≠ i₂}) (h : BigJFixedSurvivor x v₁ b j.val E r) :
    BigJFixedSurvivor z v f (e (.inr j)) E r := by
  refine bigJFixed_survivor_step ?_ ?_ d c η v₁ v hd hc h
  · exact { map := fun u => (H.glue ⟨_,u⟩).right.left.hom
            «over» := fun u => congrArg InducedCategory.Hom.hom (H.glue ⟨_,u⟩).right.w
            mark := fun u => congrArg InducedCategory.Hom.hom ((H.glue ⟨_,u⟩).right_mark j)
            natural := fun _ _ t => H.right_comm t }
  · exact fun u => (H.glue ⟨_,u⟩).mono_legs.2

end HodgeAtoms.Stack
