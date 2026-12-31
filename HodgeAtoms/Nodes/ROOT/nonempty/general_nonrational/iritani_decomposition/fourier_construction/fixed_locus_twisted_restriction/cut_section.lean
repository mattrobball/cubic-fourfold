module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_pushout
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_base_change.pushout_of_sections
import Hironaka.Scheme.BlowUp.Descent
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.ClosedUnionPushoutClosedImmersion
import StacksFrontier.AlgebraicGeometry.FormalGeometry.ProjectiveClosedSubschemeAlgebraization.IdealSheaves

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.NodeAlgebra
open AlgebraicGeometry.Scheme.IdealSheafData
namespace HodgeAtoms

/-- The scheme-theoretic intersection of the two closures is exactly the given
closed node locus if its pullback is the coordinate origin in the node charts. -/
theorem bigJFixed_cut_intersection {C S : Scheme.{0}} (U V : C.Opens)
    [QuasiCompact U.ι] [QuasiCompact V.ι] (σ : S ⟶ C) [IsClosedImmersion σ]
    (disj : Disjoint (U : Set C) V)
    (out : ∀ z ∈ Set.range σ, z ∉ U ∧ z ∉ V)
    (charts : ∀ z : C, z ∉ U → z ∉ V →
      ∃ (R B : Type) (_ : CommRing R) (_ : CommRing B)
        (_ : Algebra (NodeAlgebra R 0) B) (_ : Module.Flat (NodeAlgebra R 0) B)
        (f : Spec (.of B) ⟶ C), Flat f ∧ z ∈ Set.range f ∧
        let x := algebraMap (NodeAlgebra R 0) B (coord (0 : R) 0)
        let y := algebraMap (NodeAlgebra R 0) B (coord (0 : R) 1)
        f ⁻¹' Set.range U.ι = Set.range (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away x)))) ∧
        f ⁻¹' Set.range V.ι = Set.range (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away y)))) ∧
        σ.ker.comap f = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (Ideal.span {x} ⊔ Ideal.span {y})))).ker) :
    U.ι.ker ⊓ V.ι.ker = ⊥ ∧ σ.ker = U.ι.ker ⊔ V.ι.ker := by
  refine ⟨(bigJFixed_cut_pushout U V ?_).1, ?_⟩
  · intro z hu hv
    obtain ⟨R, B, r, b, a, m, f, hf, hz, hU, hV, _⟩ := charts z hu hv
    exact ⟨R,B,r,b,a,m,f,hf,hz,hU,hV⟩
  let J := U.ι.ker ⊔ V.ι.ker
  have eq (z : C) : σ.ker.stalkIdeal z = J.stalkIdeal z := by
    by_cases hz : z ∈ U ∨ z ∈ V
    · have hσ : z ∉ (σ.ker.support : Set C) := by
        rw [Scheme.Hom.support_ker, σ.isClosedEmbedding.isClosed_range.closure_eq]
        exact fun h => hz.elim (out z h).1 (out z h).2
      have hj : z ∉ (J.support : Set C) := by
        unfold J
        rw [support_sup]
        change z ∉ (U.ι.ker.support : Set C) ∩ (V.ι.ker.support : Set C)
        rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker, U.range_ι, V.range_ι]
        exact fun h => hz.elim (fun e => Set.disjoint_left.mp (disj.closure_right U.isOpen) e h.2)
          (fun e => Set.disjoint_left.mp (disj.symm.closure_right V.isOpen) e h.1)
      rw [stalkIdeal_eq_top_of_notMem_support _ hσ, stalkIdeal_eq_top_of_notMem_support _ hj]
    obtain ⟨R,B,_,_,_,_,f,hf,⟨u,rfl⟩,hU,hV,hσ⟩ := charts z (fun e => hz (.inl e)) (fun e => hz (.inr e))
    have he : σ.ker.comap f = J.comap f := by
      unfold J
      rw [hσ, comap_sup, bigJFixed_branch_closure R B 0 U f hU,
        bigJFixed_branch_closure R B 1 V f hV]
      simp only [Stacks.AlgebraicGeometry.Scheme.ker_SpecMap, CommRingCat.hom_ofHom,
        Ideal.mk_ker, Ideal.map_sup]
      apply Scheme.IdealSheafData.ext_of_isAffine
      simp [sup_comm]
    have hs := congrArg (fun D => stalkIdeal D u) he
    rw [stalkIdeal_comap, stalkIdeal_comap] at hs
    rw [← f.comap_stalkMap_map_eq_self u (σ.ker.stalkIdeal (f u)), hs,
      f.comap_stalkMap_map_eq_self]
  exact le_antisymm (le_of_stalkIdeal_le fun z => (eq z).le)
    (le_of_stalkIdeal_le fun z => (eq z).ge)

/-- A labelled node section separating two closed pieces gives their common
section, the pullback and pushout squares, and gluing after every base change. -/
theorem bigJFixed_cut_section {C S : Scheme.{0}} (π : C ⟶ S) (σ : S ⟶ C)
    [IsClosedImmersion σ] (hs : σ ≫ π = 𝟙 S) (I J : C.IdealSheafData)
    (h : I ⊓ J = ⊥ ∧ σ.ker = I ⊔ J) :
    ∃ (s : S ⟶ I.subscheme) (t : S ⟶ J.subscheme),
      s ≫ I.subschemeι = σ ∧ t ≫ J.subschemeι = σ ∧
      IsClosedImmersion s ∧ IsClosedImmersion t ∧
      IsPullback s t I.subschemeι J.subschemeι ∧ IsPushout s t I.subschemeι J.subschemeι ∧
      ∀ {T X Y P : Scheme.{0}} (g : T ⟶ S)
        {xf : X ⟶ I.subscheme} {xs : X ⟶ T}, IsPullback xf xs (I.subschemeι ≫ π) g →
        ∀ {yf : Y ⟶ J.subscheme} {ys : Y ⟶ T}, IsPullback yf ys (J.subschemeι ≫ π) g →
        ∀ {pf : P ⟶ C} {ps : P ⟶ T}, IsPullback pf ps π g →
        ∀ {a : T ⟶ X} {b : T ⟶ Y} {i : X ⟶ P} {j : Y ⟶ P},
          a ≫ xf = g ≫ s → a ≫ xs = 𝟙 T → b ≫ yf = g ≫ t → b ≫ ys = 𝟙 T →
          i ≫ pf = xf ≫ I.subschemeι → i ≫ ps = xs → j ≫ pf = yf ≫ J.subschemeι →
          j ≫ ps = ys → IsPushout a b i j := by
  have hi : I.subschemeι.ker ≤ σ.ker := by rw [ker_subschemeι, h.2]; exact le_sup_left
  have hj : J.subschemeι.ker ≤ σ.ker := by rw [ker_subschemeι, h.2]; exact le_sup_right
  let s := IsClosedImmersion.lift I.subschemeι σ hi
  let t := IsClosedImmersion.lift J.subschemeι σ hj
  have he : s ≫ I.subschemeι = σ := IsClosedImmersion.lift_fac ..
  have ht : t ≫ J.subschemeι = σ := IsClosedImmersion.lift_fac ..
  have cs : IsClosedImmersion s := by
    have : IsClosedImmersion (s ≫ I.subschemeι) := he.symm ▸ inferInstanceAs (IsClosedImmersion σ)
    exact IsClosedImmersion.of_comp s I.subschemeι
  have ct : IsClosedImmersion t := by
    have : IsClosedImmersion (t ≫ J.subschemeι) := ht.symm ▸ inferInstanceAs (IsClosedImmersion σ)
    exact IsClosedImmersion.of_comp t J.subschemeι
  have sup : σ.ker = I.subschemeι.ker ⊔ J.subschemeι.ker := by simpa using h.2
  have pb := Stacks.AlgebraicGeometry.isPullback_of_ker_eq_sup σ I.subschemeι J.subschemeι s t he ht sup
  have po := Stacks.AlgebraicGeometry.isPushout_of_ker_eq_inf I.subschemeι J.subschemeι σ (𝟙 C)
    s t I.subschemeι J.subschemeι he ht (Category.comp_id _) (Category.comp_id _) sup
    (by rw [Scheme.Hom.ker_eq_bot_of_isIso (𝟙 C), ker_subschemeι, ker_subschemeι, h.1])
  refine ⟨s, t, he, ht, cs, ct, pb, po, ?_⟩
  intro T X Y P g xf xs hX yf ys hY pf ps hP a b i j
  exact isPushout_sections_baseChange po π g (by rw [← Category.assoc, he, hs]) hX hY hP

end HodgeAtoms
