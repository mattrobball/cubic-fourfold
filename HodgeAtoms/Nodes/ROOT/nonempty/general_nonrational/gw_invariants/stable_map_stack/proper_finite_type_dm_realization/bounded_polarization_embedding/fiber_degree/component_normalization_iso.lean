module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.Curves.Prestable

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_bijection
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Normalization.Basic
import Mathlib.Topology.Connected.Clopen

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- On a prestable curve over an algebraically closed field, the relative normalization of
an irreducible component is isomorphic over the curve to the corresponding open irreducible
component of the full normalization. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.component_normalization_iso"]
theorem component_normalization_iso
    (K : Type u) [Field K] [IsAlgClosed K]
    (D : Scheme.{u}) (ρ : D ⟶ Spec (.of K)) [PrestableFamily ρ]
    [QuasiCompact (Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint))]
    [QuasiSeparated (Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint))]
    [AlgebraicGeometry.IsNoetherian (Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint)).normalization]
    (v : Set D) (hv : v ∈ irreducibleComponents D)
    (Z : Set (Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint)).normalization)
    (hZ : Z ∈ irreducibleComponents (Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint)).normalization)
    (hclosure : closure ((Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint)).fromNormalization '' Z) = v) :
    let gAll := Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint)
    let g := D.fromSpecResidueField hv.1.genericPoint
    ∃ ψ : g.normalization ≅ (gAll.normalization.irreducibleComponentOpen Z).toScheme,
      ψ.hom ≫ (gAll.normalization.irreducibleComponentOpen Z).ι ≫ gAll.fromNormalization =
        g.fromNormalization := by
  classical
  have : AlgebraicGeometry.IsNoetherian D := {
    __ := LocallyOfFiniteType.isLocallyNoetherian ρ
    __ := QuasiCompact.compactSpace_of_compactSpace ρ }
  have : Finite (irreducibleComponents D) := finite_irreducibleComponents_of_isNoetherian
  have : AlgebraicGeometry.IsReduced D :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := ρ)).isReduced
  let X : irreducibleComponents D → Scheme.{u} :=
    fun W => Spec (D.residueField W.property.1.genericPoint)
  let f : ∀ W, X W ⟶ D := fun W => D.fromSpecResidueField W.property.1.genericPoint
  let i : irreducibleComponents D := ⟨v, hv⟩
  let g := f i
  let G := Sigma.desc f
  let j := g.normalizationMap G (Sigma.ι X i) (by simp [g, G])
  have hfac : j ≫ G.fromNormalization = g.fromNormalization := by simp [j]
  -- Split off the chosen summand, then normalize the binary coproduct.
  have hj : IsOpenImmersion j := by
    let J := {w : irreducibleComponents D // w ≠ i}
    let B : J → Scheme.{u} := fun w => X w.val
    let a := Sigma.ι X i
    let b : (∐ B) ⟶ ∐ X := Sigma.desc fun w : J => Sigma.ι X w.val
    let glue {Y : Scheme.{u}} (l : X i ⟶ Y) (r : (∐ B) ⟶ Y) : (∐ X) ⟶ Y :=
      Sigma.desc fun w => if h : w = i then eqToHom (congrArg X h) ≫ l
        else Sigma.ι B ⟨w, h⟩ ≫ r
    have hb (w : J) : Sigma.ι B w ≫ b = Sigma.ι X w.val := Sigma.ι_comp_desc _ _
    let c : IsColimit (BinaryCofan.mk a b) := BinaryCofan.IsColimit.mk _
      (fun l r => glue l r)
      (fun l r => by
        change Sigma.ι X i ≫ glue l r = l
        simp [glue])
      (fun l r => by
        change b ≫ glue l r = r
        apply Sigma.hom_ext
        rintro ⟨w, hw⟩
        rw [← Category.assoc, hb]
        simp [glue, hw])
      (fun l r m hl hr => by
        change a ≫ m = l at hl
        change b ≫ m = r at hr
        refine Sigma.hom_ext (f := X) m (glue l r) fun w => ?_
        by_cases h : w = i
        · subst w
          simpa [a, glue] using hl
        · have he := congrArg (fun t => Sigma.ι B ⟨w, h⟩ ≫ t) hr
          rw [← Category.assoc, hb] at he
          simpa [glue, h] using he)
    have : ∀ w : J, Finite (B w) := fun w => inferInstanceAs (Finite (X w.val))
    have : Finite (∐ B : Scheme.{u}) := (sigmaMk B).finite_iff.mp inferInstance
    have : QuasiCompact a := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
    have : QuasiSeparated a := QuasiSeparated.of_quasiSeparatedSpace _
    have : QuasiCompact b := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
    have : QuasiSeparated b := QuasiSeparated.of_quasiSeparatedSpace _
    -- Transport the open immersion across the coproduct injection identity.
    have H (k : X i ⟶ D) [QuasiCompact k] [QuasiSeparated k] (hk : a ≫ G = k) :
        IsOpenImmersion (k.normalizationMap G a hk) := by
      subst k
      have hmap : (a ≫ G).normalizationMap G a rfl =
          coprod.inl ≫ (G.normalizationCoprodIso c).hom := by
        refine Scheme.Hom.normalization.hom_ext (a ≫ G) _ _ G.fromNormalization ?_ ?_ ?_
        · exact ((a ≫ G).toNormalization_normalizationMap G a rfl).trans
            (G.toNormalization_inl_normalizationCoprodIso_hom c).symm
        · exact (a ≫ G).normalizationMap_fromNormalization G a rfl
        · rw [Category.assoc]
          exact G.inl_normalizationCoprodIso_hom_fromNormalization c
      rw [hmap]
      infer_instance
    exact H g (by simp [a, G, g])
  let A : Set G.normalization := Set.range j
  have hclopen : IsClopen A := ⟨j.isClosedMap.isClosed_range, j.isOpenEmbedding.isOpen_range⟩
  have hirr : IsIrreducible A := by
    simpa [A] using (IrreducibleSpace.isIrreducible_univ g.normalization).image j
      j.continuous.continuousOn
  have hA : A ∈ irreducibleComponents G.normalization := by
    refine ⟨hirr, fun W hW hAW => ?_⟩
    obtain ⟨x, hx⟩ := hirr.nonempty
    exact hW.isConnected.isPreconnected.subset_isClopen hclopen ⟨x, hAW hx, hx⟩
  -- The closure of the image in D identifies this component uniquely.
  have hcl : closure (G.fromNormalization '' A) = v := calc
    closure (G.fromNormalization '' A) = closure (Set.range (j ≫ G.fromNormalization)) := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    _ = closure (Set.range g.fromNormalization) := by rw [hfac]
    _ = closure (g.fromNormalization '' closure (Set.range g.toNormalization)) := by
      rw [g.toNormalization.denseRange.closure_range, Set.image_univ]
    _ = closure (g.fromNormalization '' Set.range g.toNormalization) :=
      closure_image_closure g.fromNormalization.continuous
    _ = closure (Set.range (g.toNormalization ≫ g.fromNormalization)) := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    _ = closure (Set.range g) := by rw [Scheme.Hom.toNormalization_fromNormalization]
    _ = v := by
      rw [show g = D.fromSpecResidueField hv.1.genericPoint from rfl,
        Scheme.range_fromSpecResidueField]
      exact hv.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ hv)
  have hbij : Set.BijOn (fun W : Set G.normalization => closure (G.fromNormalization '' W))
      (irreducibleComponents G.normalization) (irreducibleComponents D) :=
    normalization_component_bijection K D ρ
  have hZA : Z = A := hbij.injOn hZ hA (hclosure.trans hcl.symm)
  let U := G.normalization.irreducibleComponentOpen Z
  have hr : Set.range j = Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    change A = (G.normalization.irreducibleComponentOpen Z : Set G.normalization)
    rw [hZA]
    refine Set.Subset.antisymm ?_ ?_
    · intro x hxA
      rintro ⟨W, ⟨hW, hWA⟩, hxW⟩
      have hsub := hW.1.isConnected.isPreconnected.subset_isClopen hclopen ⟨x, hxW, hxA⟩
      exact hWA (Set.mem_singleton_iff.mpr (hsub.antisymm (hW.2 hirr hsub)))
    · intro x hx
      have hx' : x ∈ ⋃₀ irreducibleComponents G.normalization := by
        rw [sUnion_irreducibleComponents]
        trivial
      obtain ⟨W, hW, hxW⟩ := hx'
      by_contra hxA
      exact hx ⟨W, ⟨hW, fun e => hxA (Set.mem_singleton_iff.mp e ▸ hxW)⟩, hxW⟩
  refine ⟨IsOpenImmersion.isoOfRangeEq j U.ι hr, ?_⟩
  rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, hfac]

end HodgeAtoms
