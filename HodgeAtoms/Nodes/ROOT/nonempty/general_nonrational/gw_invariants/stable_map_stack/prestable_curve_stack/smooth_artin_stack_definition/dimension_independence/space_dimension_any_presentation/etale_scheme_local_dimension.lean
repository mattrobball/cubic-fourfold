module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.RingTheory.Unramified.LocalStructure
public import TauCeti.Topology.KrullDimension.Local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.local_dimension.local_dim_bridge

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.SmoothArtin

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.space_dimension_any_presentation.etale_scheme_local_dimension.etale_scheme_local_dimension_le"]
theorem etale_scheme_local_dimension_le
    (U V : Scheme) (f : U ⟶ V) [Etale f] (u : U) :
    TauCeti.topologicalKrullDimAt _ u ≤ TauCeti.topologicalKrullDimAt _ (f u) := by
  classical
  simp only [← openNeighbourhoodKrullDimension_eq_TauCeti]
  refine le_iInf fun W => le_iInf fun hfu => ?_
  let T : U.Opens := ⟨f ⁻¹' (W : Set V), f.continuous.isOpen_preimage (W : Set V) W.isOpen⟩
  have huT : u ∈ T := hfu
  have hloc : LocallyQuasiFinite f := by
    refine ⟨?_⟩
    intro A hA B hB hBA
    have hφ : RingHom.Etale (f.appLE A B hBA).hom := f.etale_appLE hA hB hBA
    have hqf : RingHom.QuasiFinite (f.appLE A B hBA).hom := by
      algebraize [(f.appLE A B hBA).hom]
      have hess : Algebra.EssFiniteType (Γ(V, A)) (Γ(U, B)) := by infer_instance
      have hform : Algebra.FormallyUnramified (Γ(V, A)) (Γ(U, B)) := by infer_instance
      have hqf_of : ∀ [Algebra.EssFiniteType (Γ(V, A)) (Γ(U, B))]
          [Algebra.FormallyUnramified (Γ(V, A)) (Γ(U, B))],
          Algebra.QuasiFinite (Γ(V, A)) (Γ(U, B)) := by
        intro
        infer_instance
      change Algebra.QuasiFinite (Γ(V, A)) (Γ(U, B))
      exact @hqf_of hess hform
    exact hqf
  have hdim : topologicalKrullDim (↥(T : Set U)) ≤ topologicalKrullDim (↥(W : Set V)) := by
    let g : ↥(T : Set U) → ↥(W : Set V) := fun x => ⟨f x, x.property⟩
    let : QuasiSober ↥(T : Set U) := T.isOpenEmbedding'.quasiSober
    let : QuasiSober ↥(W : Set V) := W.isOpenEmbedding'.quasiSober
    have hstrict : @StrictMono ↥(T : Set U) ↥(W : Set V)
        (specializationPreorder _) (specializationPreorder _) g := by
      intro a b hab
      change b ⤳ a ∧ ¬a ⤳ b at hab
      refine ⟨?_, ?_⟩
      · exact (subtype_specializes_iff (g b) (g a)).mpr
          (((subtype_specializes_iff b a).mp hab.1).map f.continuous)
      · intro hback
        have hforwardVal : (g b : V) ⤳ g a :=
          ((subtype_specializes_iff b a).mp hab.1).map f.continuous
        have hbackVal : (g a : V) ⤳ g b := (subtype_specializes_iff (g a) (g b)).mp hback
        have hfb : f (b : U) = f (a : U) :=
          Inseparable.eq (Specializes.antisymm hforwardVal hbackVal)
        have hbaU : (b : U) ⤳ (a : U) := (subtype_specializes_iff b a).mp hab.1
        have hdisc := @Scheme.Hom.isDiscrete_preimage_singleton U V f hloc (f (b : U))
        have hb : (b : U) ∈ f ⁻¹' {f (b : U)} := by simp
        have ha : (a : U) ∈ f ⁻¹' {f (b : U)} := by
          change f (a : U) = f (b : U)
          exact hfb.symm
        have hval : (b : U) = (a : U) := hdisc.eq_of_specializes hbaU hb ha
        have habEq : b = a := Subtype.ext hval
        subst b
        apply hab.2
        exact specializes_rfl
    change Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥(T : Set U)) ≤
      Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥(W : Set V))
    rw [@Order.krullDim_eq_of_orderIso
        (TopologicalSpace.IrreducibleCloseds ↥(T : Set U)) ↥(T : Set U)
        inferInstance (specializationPreorder _) (irreducibleSetEquivPoints (α := ↥(T : Set U))),
      @Order.krullDim_eq_of_orderIso
        (TopologicalSpace.IrreducibleCloseds ↥(W : Set V)) ↥(W : Set V)
        inferInstance (specializationPreorder _) (irreducibleSetEquivPoints (α := ↥(W : Set V)))]
    exact @Order.krullDim_le_of_strictMono _ _ (specializationPreorder _) (specializationPreorder _) g hstrict
  exact (iInf_le_of_le T (iInf_le_of_le huT le_rfl)).trans hdim

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.space_dimension_any_presentation.etale_scheme_local_dimension.etale_scheme_local_dimension_ge"]
theorem etale_scheme_local_dimension_ge
    (U V : Scheme) (f : U ⟶ V) [Etale f] (u : U) :
    TauCeti.topologicalKrullDimAt _ (f u) ≤ TauCeti.topologicalKrullDimAt _ u := by
  classical
  simp only [← openNeighbourhoodKrullDimension_eq_TauCeti]
  refine le_iInf fun W => le_iInf fun hu => ?_
  let T : V.Opens := ⟨f '' (W : Set U), f.isOpenMap _ W.isOpen⟩
  have hfu : f u ∈ T := ⟨u, hu, rfl⟩
  have hdim : topologicalKrullDim T ≤ topologicalKrullDim W := by
    change topologicalKrullDim ↥(T : Set V) ≤ topologicalKrullDim ↥(W : Set U)
    let : QuasiSober ↥(W : Set U) := W.isOpenEmbedding'.quasiSober
    let : QuasiSober ↥(T : Set V) := T.isOpenEmbedding'.quasiSober
    let g : ↥(W : Set U) → ↥(T : Set V) := fun a => ⟨f a, ⟨a, a.property, rfl⟩⟩
    have hsurj : Function.Surjective g := by
      intro b
      obtain ⟨a, ha, hab⟩ := b.property
      exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
    have hlift : ∀ (a : ↥(W : Set U)) (b : ↥(T : Set V)),
        b ⤳ g a → ¬g a ⤳ b →
        ∃ a' : ↥(W : Set U), a' ⤳ a ∧ ¬a ⤳ a' ∧ g a' = b := by
      intro a b hab hnot
      have hspec : (b : V) ⤳ f a := (subtype_specializes_iff b (g a)).mp hab
      obtain ⟨a', hspec', hfa'⟩ := Flat.generalizingMap f hspec
      let aW : ↥(W : Set U) := ⟨a', hspec'.mem_open W.isOpen a.property⟩
      have haW : aW ⤳ a := (subtype_specializes_iff aW a).mpr hspec'
      have hgaW : g aW = b := Subtype.ext hfa'
      refine ⟨aW, haW, ?_, hgaW⟩
      intro hback
      apply hnot
      apply (subtype_specializes_iff (g a) b).mpr
      have hmapback : f a ⤳ f aW :=
        ((subtype_specializes_iff a aW).mp hback).map f.continuous
      exact hfa' ▸ hmapback
    have hchains : ∀ p : @LTSeries ↥(T : Set V) (specializationPreorder _),
        ∃ q : @LTSeries ↥(W : Set U) (specializationPreorder _),
          q.length = p.length ∧ g q.last = p.last := by
      intro p
      induction p using RelSeries.inductionOn' with
      | singleton b =>
          obtain ⟨a, ha⟩ := hsurj b
          exact ⟨RelSeries.singleton _ a, rfl, ha⟩
      | snoc p b hpb ih =>
          change b ⤳ p.last ∧ ¬p.last ⤳ b at hpb
          obtain ⟨q, hlen, hlast⟩ := ih
          have hqb : b ⤳ g q.last ∧ ¬g q.last ⤳ b := hlast.symm ▸ hpb
          obtain ⟨a, hqa, hnot, hga⟩ := hlift q.last b hqb.1 hqb.2
          refine ⟨q.snoc a ⟨hqa, hnot⟩, ?_, ?_⟩
          · simpa only [RelSeries.snoc_length] using congrArg (· + 1) hlen
          · simpa only [RelSeries.last_snoc] using hga
    change Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥(T : Set V)) ≤
      Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥(W : Set U))
    rw [@Order.krullDim_eq_of_orderIso
        (TopologicalSpace.IrreducibleCloseds ↥(T : Set V)) ↥(T : Set V)
        inferInstance (specializationPreorder _) (irreducibleSetEquivPoints (α := ↥(T : Set V))),
      @Order.krullDim_eq_of_orderIso
        (TopologicalSpace.IrreducibleCloseds ↥(W : Set U)) ↥(W : Set U)
        inferInstance (specializationPreorder _) (irreducibleSetEquivPoints (α := ↥(W : Set U)))]
    refine iSup_le fun p => ?_
    obtain ⟨q, hlen, _⟩ := hchains p
    rw [← hlen]
    exact @Order.LTSeries.length_le_krullDim ↥(W : Set U) (specializationPreorder _) q
  exact (iInf_le_of_le T (iInf_le_of_le hfu le_rfl)).trans hdim

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.space_dimension_any_presentation.etale_scheme_local_dimension"]
theorem etale_scheme_local_dimension
    (U V : Scheme) (f : U ⟶ V) [Etale f] (u : U) :
    TauCeti.topologicalKrullDimAt _ u = TauCeti.topologicalKrullDimAt _ (f u) := by
  exact le_antisymm (etale_scheme_local_dimension_le U V f u) (etale_scheme_local_dimension_ge U V f u)

end HodgeAtoms.SmoothArtin
