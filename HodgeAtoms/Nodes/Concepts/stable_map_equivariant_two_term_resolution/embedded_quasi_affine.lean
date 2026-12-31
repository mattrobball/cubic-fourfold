module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.graph
public import StacksFrontier.AlgebraicGeometry.Quot.PolarizedHilbertFunctionComparison
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.GrassmannianPoint
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.quot_quasi_affine
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.twisted_direct_image
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.embedded_family

public section
universe u
open CategoryTheory Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry Stacks.AlgebraicGeometry.ProjectiveQuot
open HodgeAtoms.BihomogeneousHilbert Stacks.AmpleProjectiveImmersion

namespace HodgeAtoms.Stack

/-- The map of fibre products over `V` induced by a map `a` to `H` over `V`. -/
local notation3 "bc[" h ", " w ", " a ", " e "]" =>
  pullback.lift (f := h) (g := w) (pullback.fst _ w ≫ a) (pullback.snd _ w)
    ((Category.assoc _ _ _).trans ((congrArg (fun k => pullback.fst _ w ≫ k) e).trans
      pullback.condition))

/-- If a map to projective space factors through `i : W ⟶ ℙⁿ_V`, the pullback of `𝒪(1)` is the
pullback of the restriction of `𝒪(1)` to `W`. -/
theorem nonempty_pullback_twistingSheaf_iso {V W X : Scheme.{u}} {n : ℕ}
    (i : W ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOver n V) {M : W.Modules}
    (eM : M ≅ (Scheme.Modules.pullback i).obj (projectiveSpaceTwistingSheaf n V)) (q : X ⟶ W)
    (f : X ⟶ Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n)
    (hf : q ≫ i ≫ projectiveSpaceOver.toIntegralAtUniverse n V = f) :
    Nonempty ((Scheme.Modules.pullback f).obj (twistingSheafAtUniverse.{u} n) ≅
      (Scheme.Modules.pullback q).obj M) :=
  ⟨(Scheme.Modules.pullbackCongr hf).symm.app _ ≪≫
    ((Scheme.Modules.pullbackComp q (i ≫ projectiveSpaceOver.toIntegralAtUniverse n V)).app
      (twistingSheafAtUniverse.{u} n)).symm ≪≫
    (Scheme.Modules.pullback q).mapIso
      (((Scheme.Modules.pullbackComp i (projectiveSpaceOver.toIntegralAtUniverse n V)).app
        (twistingSheafAtUniverse.{u} n)).symm ≪≫ eM.symm)⟩

/-- A map to `W ⊆ ℙⁿ_V` is determined by the composites to `V` and to projective space. -/
theorem eq_of_comp_toIntegral_eq {V W T : Scheme.{u}} {n : ℕ} (w : W ⟶ V)
    (i : W ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOver n V) [IsClosedImmersion i]
    (hi : i ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n V ↘ V) = w) (a b : T ⟶ W)
    (h₁ : a ≫ w = b ≫ w)
    (h₂ : a ≫ i ≫ projectiveSpaceOver.toIntegralAtUniverse n V =
      b ≫ i ≫ projectiveSpaceOver.toIntegralAtUniverse n V) : a = b := by
  subst hi
  refine (cancel_mono i).mp (pullback.hom_ext ?_ ?_)
  · exact (Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm)

/-- Let `W` be a closed subscheme of projective space over an affine scheme `V` and `M` the
restriction of `𝒪(1)`. Let `H` be a separated `V`-scheme of finite type with a flat family of
closed subschemes of `W` and finitely many maps to `W` that together separate points. Let `U` be
affine over `H`, and let `C` be the pullback of the family. If the direct sum of the direct image
of a suitable tensor power of `M` on `C` and of the pullbacks of `M` along the maps is free on `U`,
then `U` is quasi-affine. -/
theorem isQuasiAffine_of_embeddedFamily {V W : Scheme.{u}} [IsAffine V] (w : W ⟶ V) {n : ℕ}
    (i : W ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOver n V) [IsClosedImmersion i]
    (hi : i ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n V ↘ V) = w)
    {H U C : Scheme.{u}} (h : H ⟶ V) [IsSeparated h] [LocallyOfFiniteType h] [QuasiCompact h]
    (J : (pullback h w).IdealSheafData) [Flat (J.subschemeι ≫ pullback.fst h w)]
    [LocallyOfFinitePresentation (J.subschemeι ≫ pullback.fst h w)] {P : Polynomial ℚ}
    (hJ : familyOfClosedImmersion (J.map (graphEmbedding w i hi h)).subschemeι ∈
      hilbertFamilies n 1 P H) {I : Type} [Fintype I] (σ : I → (H ⟶ W))
    (hσ : ∀ j, σ j ≫ w = h)
    (hsep : ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ V) (a b : T ⟶ H) (ha : a ≫ h = t) (hb : b ≫ h = t),
      J.comap (bc[h, w, a, ha] : pullback t w ⟶ pullback h w) =
        J.comap (bc[h, w, b, hb] : pullback t w ⟶ pullback h w) →
      (∀ j, a ≫ σ j = b ≫ σ j) → a = b)
    (g : U ⟶ H) [IsAffineHom g] (t : U ⟶ V) (hg : g ≫ h = t) (c : C ⟶ pullback t w)
    [IsClosedImmersion c]
    (hc : c.ker = J.comap (bc[h, w, g, hg] : pullback t w ⟶ pullback h w)) {M : W.Modules}
    (eM : M ≅ (Scheme.Modules.pullback i).obj (projectiveSpaceTwistingSheaf n V)) {N : C.Modules}
    (eN : (Scheme.Modules.pullback (c ≫ pullback.snd t w)).obj M ≅ N) {R : ℕ}
    (e : Nonempty ((⨁ fun o : Option I => o.elim
        ((Scheme.Modules.pushforward (c ≫ pullback.fst t w)).obj
          (TauCeti.tensorPow N (regularityIndex.{u} n 1 P)))
        (fun j => (Scheme.Modules.pullback (g ≫ σ j)).obj M) : U.Modules) ≅
      SheafOfModules.free (R := U.ringCatSheaf) (ULift.{u} (Fin R)))) :
    U.IsQuasiAffine := by
  obtain ⟨e⟩ := e
  obtain ⟨eF⟩ := nonempty_quotient_baseChange_iso w i hi h J t g hg c hc
  have hκ : (c ≫ pullback.snd t w) ≫ i ≫ projectiveSpaceOver.toIntegralAtUniverse n V =
      (c ≫ graphEmbedding w i hi t) ≫ projectiveSpaceOver.toIntegralAtUniverse n U := by
    rw [← projectiveSpaceOverMap_snd n t, Category.assoc, Category.assoc,
      ← Category.assoc (graphEmbedding w i hi t), graphEmbedding_map, Category.assoc]
  obtain ⟨eO⟩ := nonempty_pullback_twistingSheaf_iso i eM (c ≫ pullback.snd t w) _ hκ
  obtain ⟨e₀⟩ := nonempty_pushforward_twist_iso (c ≫ graphEmbedding w i hi t) eF
    ((Scheme.Modules.pullbackComp (c ≫ graphEmbedding w i hi t)
      (projectiveSpaceOver.toIntegralAtUniverse n U)).app (twistingSheafAtUniverse.{u} n) ≪≫
      eO ≪≫ eN) (regularityIndex.{u} n 1 P)
    (p := c ≫ pullback.fst t w)
    ((Category.assoc _ _ _).trans (congrArg (fun k => c ≫ k) (graphEmbedding_structure w i hi t)))
  have e₁ := fun j => nonempty_pullback_twistingSheaf_iso i eM (g ≫ σ j)
    (g ≫ σ j ≫ i ≫ projectiveSpaceOver.toIntegralAtUniverse n V) (Category.assoc _ _ _)
  refine isQuasiAffine_of_hilbertFamily h le_rfl hJ
    (fun j => σ j ≫ i ≫ projectiveSpaceOver.toIntegralAtUniverse n V) ?_ g ⟨?_ ≪≫ e⟩
  · intro T a b hab hK hc
    refine hsep (a ≫ h) a b rfl hab.symm (comap_eq_of_baseChange_eq w i hi h J _ a b rfl hab.symm hK)
      fun j => eq_of_comp_toIntegral_eq w i hi _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, hσ j, hab]
    · exact (Category.assoc _ _ _).trans ((hc j).trans (Category.assoc _ _ _).symm)
  · exact biproduct.mapIso fun o => match o with
      | none => e₀
      | some j => (e₁ j).some

end HodgeAtoms.Stack
