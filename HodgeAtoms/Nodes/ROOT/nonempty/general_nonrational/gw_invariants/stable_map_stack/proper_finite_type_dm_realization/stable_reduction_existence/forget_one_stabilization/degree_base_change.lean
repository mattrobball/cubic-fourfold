module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import StacksFrontier.AlgebraicGeometry.FibreDimension.AffineComponents

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- An isomorphism of schemes identifies the normalizations of the residue field points at
corresponding points. -/
private theorem exists_normalization_iso {X X' : Scheme.{u}} (e : X' ≅ X) (x : X') (y : X)
    (hy : y = e.hom x) :
    ∃ θ : (X'.fromSpecResidueField x).normalization ≅ (X.fromSpecResidueField y).normalization,
      θ.hom ≫ (X.fromSpecResidueField y).fromNormalization =
        (X'.fromSpecResidueField x).fromNormalization ≫ e.hom := by
  subst hy
  let g := X.fromSpecResidueField (e.hom x)
  let g' := X'.fromSpecResidueField x
  let κ : Spec (X'.residueField x) ≅ Spec (X.residueField (e.hom x)) :=
    asIso (Spec.map (e.hom.residueFieldMap x))
  have hκ : κ.hom ≫ g = g' ≫ e.hom :=
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField e.hom x
  have h₁ : g' = (κ.hom ≫ g.toNormalization) ≫ (g.fromNormalization ≫ e.inv) := by
    rw [Category.assoc, g.toNormalization_fromNormalization_assoc, reassoc_of% hκ, e.hom_inv_id,
      Category.comp_id]
  have h₂ : g = (κ.inv ≫ g'.toNormalization) ≫ (g'.fromNormalization ≫ e.hom) := by
    rw [Category.assoc, g'.toNormalization_fromNormalization_assoc, ← hκ, κ.inv_hom_id_assoc]
  let a := g'.normalizationDesc _ _ h₁
  let b := g.normalizationDesc _ _ h₂
  have ha₁ : g'.toNormalization ≫ a = κ.hom ≫ g.toNormalization :=
    g'.toNormalization_normalizationDesc _ _ h₁
  have hb₁ : g.toNormalization ≫ b = κ.inv ≫ g'.toNormalization :=
    g.toNormalization_normalizationDesc _ _ h₂
  have ha₂ : a ≫ g.fromNormalization = g'.fromNormalization ≫ e.hom := by
    have h := g'.normalizationDesc_comp _ _ h₁
    rw [← Category.assoc, Iso.comp_inv_eq] at h
    exact h
  have hb₂ : b ≫ g'.fromNormalization = g.fromNormalization ≫ e.inv := by
    have h := g.normalizationDesc_comp _ _ h₂
    rw [← Category.assoc] at h
    exact (Iso.eq_comp_inv e).2 h
  refine ⟨⟨a, b, ?_, ?_⟩, ha₂⟩
  · refine Scheme.Hom.normalization.hom_ext g' _ _ g'.fromNormalization ?_ ?_
      (Category.id_comp _)
    · rw [reassoc_of% ha₁, hb₁, κ.hom_inv_id_assoc, Category.comp_id]
    · rw [Category.assoc, hb₂, reassoc_of% ha₂, e.hom_inv_id, Category.comp_id]
  · refine Scheme.Hom.normalization.hom_ext g _ _ g.fromNormalization ?_ ?_
      (Category.id_comp _)
    · rw [reassoc_of% hb₁, ha₁, κ.inv_hom_id_assoc, Category.comp_id]
    · rw [Category.assoc, ha₂, reassoc_of% hb₂, e.inv_hom_id, Category.comp_id]

/-- **Nonnegative component degrees pass to base changes.** If `L` has nonnegative degree on the
normalization of every irreducible component of every geometric fibre of `π`, then so does the
pullback of `L` to any base change of `π`. -/
@[blueprint "HodgeAtoms.componentDegree_nonneg_of_isPullback"]
theorem componentDegree_nonneg_of_isPullback {C S C' T : Scheme.{u}} {π : C ⟶ S} {π' : C' ⟶ T}
    {g' : C' ⟶ C} {g : T ⟶ S} (h : IsPullback g' π' π g) (L : InvertibleSheaf C)
    (hnonneg : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
        let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
        0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
          ((InvertibleSheaf.pullback (pullback.fst π s)).obj L))) :
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T),
      ∀ (v : Set ↥(pullback π' s)) (hv : v ∈ irreducibleComponents ↥(pullback π' s)),
        let g := (pullback π' s).fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π' s⟩
        0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
          ((InvertibleSheaf.pullback (pullback.fst π' s)).obj
            ((InvertibleSheaf.pullback g').obj L))) := by
  intro K _ _ s v' hv'
  have hsq : IsPullback (pullback.fst π' s ≫ g') (pullback.snd π' s) π (s ≫ g) :=
    (IsPullback.of_hasPullback π' s).paste_horiz h
  let e : pullback π' s ≅ pullback π (s ≫ g) := hsq.isoPullback
  have he1 : e.hom ≫ pullback.fst π (s ≫ g) = pullback.fst π' s ≫ g' := hsq.isoPullback_hom_fst
  have he2 : e.hom ≫ pullback.snd π (s ≫ g) = pullback.snd π' s := hsq.isoPullback_hom_snd
  let v : Set ↥(pullback π (s ≫ g)) := Scheme.homeoOfIso e '' v'
  have hv : v ∈ irreducibleComponents ↥(pullback π (s ≫ g)) :=
    Stacks.Homeomorph.image_mem_irreducibleComponents (Scheme.homeoOfIso e) hv'
  have hgen : hv.1.genericPoint = e.hom hv'.1.genericPoint := by
    have h1 : IsGenericPoint hv'.1.genericPoint v' := by
      have := hv'.1.isGenericPoint_genericPoint_closure
      rwa [(isClosed_of_mem_irreducibleComponents v' hv').closure_eq] at this
    have h2 : IsGenericPoint hv.1.genericPoint v := by
      have := hv.1.isGenericPoint_genericPoint_closure
      rwa [(isClosed_of_mem_irreducibleComponents v hv).closure_eq] at this
    have h3 := h1.image (Scheme.homeoOfIso e).continuous
    rw [show closure (Scheme.homeoOfIso e '' v') = v from
      (isClosed_of_mem_irreducibleComponents v hv).closure_eq] at h3
    exact h2.eq h3
  obtain ⟨θ, hθ⟩ := exists_normalization_iso e hv'.1.genericPoint hv.1.genericPoint hgen
  have h0 := hnonneg K (s ≫ g) v hv
  dsimp only at h0 ⊢
  set ν := ((pullback π (s ≫ g)).fromSpecResidueField hv.1.genericPoint).fromNormalization
  set ν' := ((pullback π' s).fromSpecResidueField hv'.1.genericPoint).fromNormalization
  letI : ((pullback π (s ≫ g)).fromSpecResidueField hv.1.genericPoint).normalization.Over
      (Spec (.of K)) := ⟨ν ≫ pullback.snd π (s ≫ g)⟩
  letI : ((pullback π' s).fromSpecResidueField hv'.1.genericPoint).normalization.Over
      (Spec (.of K)) := ⟨ν' ≫ pullback.snd π' s⟩
  have hover : θ.hom ≫ (ν ≫ pullback.snd π (s ≫ g)) = ν' ≫ pullback.snd π' s := by
    rw [reassoc_of% hθ, he2]
  have key := LineBundleClass.eulerDegree_pullback_of_isIso (k := K) θ.hom hover
    (LineBundleClass.pullback ν (LineBundleClass.pullback (pullback.fst π (s ≫ g))
      (LineBundleClass.mk L)))
  have hcomp : θ.hom ≫ ν ≫ pullback.fst π (s ≫ g) = ν' ≫ pullback.fst π' s ≫ g' := by
    rw [reassoc_of% hθ, he1]
  simp only [LineBundleClass.pullback_comp, Category.assoc, hcomp] at key
  simp only [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk] at key
  have h1 : LineBundleClass.mk ((InvertibleSheaf.pullback ν').obj
      ((InvertibleSheaf.pullback (pullback.fst π' s)).obj ((InvertibleSheaf.pullback g').obj L))) =
      LineBundleClass.mk ((InvertibleSheaf.pullback (ν' ≫ pullback.fst π' s ≫ g')).obj L) := by
    simp only [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]
  have h2 : LineBundleClass.mk ((InvertibleSheaf.pullback ν).obj
      ((InvertibleSheaf.pullback (pullback.fst π (s ≫ g))).obj L)) =
      LineBundleClass.mk ((InvertibleSheaf.pullback (ν ≫ pullback.fst π (s ≫ g))).obj L) := by
    simp only [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]
  rw [← LineBundleClass.eulerDegree_mk, h1, LineBundleClass.eulerDegree_mk, key,
    ← LineBundleClass.eulerDegree_mk, ← h2, LineBundleClass.eulerDegree_mk]
  exact h0

/-- **The degree of `L` on geometric fibres passes to base changes.** -/
@[blueprint "HodgeAtoms.one_le_eulerDegree_of_isPullback"]
theorem one_le_eulerDegree_of_isPullback {C S C' T : Scheme.{u}} {π : C ⟶ S} {π' : C' ⟶ T}
    {g' : C' ⟶ C} {g : T ⟶ S} (h : IsPullback g' π' π g) (L : InvertibleSheaf C)
    (hpos : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
      1 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (pullback.fst π s)).obj L)) :
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T),
      letI : (pullback π' s).Over (Spec (.of K)) := ⟨pullback.snd π' s⟩
      1 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (pullback.fst π' s)).obj
        ((InvertibleSheaf.pullback g').obj L)) := by
  intro K _ _ s
  have hsq : IsPullback (pullback.fst π' s ≫ g') (pullback.snd π' s) π (s ≫ g) :=
    (IsPullback.of_hasPullback π' s).paste_horiz h
  let e : pullback π' s ≅ pullback π (s ≫ g) := hsq.isoPullback
  have he1 : e.hom ≫ pullback.fst π (s ≫ g) = pullback.fst π' s ≫ g' := hsq.isoPullback_hom_fst
  have he2 : e.hom ≫ pullback.snd π (s ≫ g) = pullback.snd π' s := hsq.isoPullback_hom_snd
  letI : (pullback π (s ≫ g)).Over (Spec (.of K)) := ⟨pullback.snd π (s ≫ g)⟩
  letI : (pullback π' s).Over (Spec (.of K)) := ⟨pullback.snd π' s⟩
  have key := LineBundleClass.eulerDegree_pullback_of_isIso (k := K) e.hom he2
    (LineBundleClass.pullback (pullback.fst π (s ≫ g)) (LineBundleClass.mk L))
  simp only [LineBundleClass.pullback_comp, he1] at key
  have h1 : LineBundleClass.mk ((InvertibleSheaf.pullback (pullback.fst π' s)).obj
      ((InvertibleSheaf.pullback g').obj L)) =
      LineBundleClass.pullback (pullback.fst π' s ≫ g') (LineBundleClass.mk L) := by
    simp only [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]
  rw [← LineBundleClass.eulerDegree_mk, h1, key, LineBundleClass.pullback_mk,
    LineBundleClass.eulerDegree_mk]
  exact hpos K (s ≫ g)

end HodgeAtoms
