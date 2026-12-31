module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child1
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child2
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Algebra.Homology.ShortComplex.Ab
import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child1.api.smoothIntegerInclusion_apply
import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child2.api.smoothExponential_apply
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.holomorphic_smooth_exponential_boundary_naturality.inclusion_morphism_of_exponential_sequences.smooth_exponential_kernel

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold
namespace HodgeAtoms

/-- Given a proof that the smooth integer inclusion and smooth exponential morphism compose to
zero, the resulting short complex is exact at its middle object. -/
@[blueprint "def.concept.smooth_exponential_sequence_and_transition_class.child3.exponential_exact"]
lemma smoothExponential_exact (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M]
    (hzero : smoothIntegerInclusion d M ≫ smoothExponential d M = 0) :
    (ShortComplex.mk (smoothIntegerInclusion d M) (smoothExponential d M) hzero).Exact := by
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x
  rw [CategoryTheory.ShortComplex.ab_exact_iff]
  intro z hz
  let S := ShortComplex.mk (smoothIntegerInclusion d M) (smoothExponential d M) hzero
  obtain ⟨U, hxU, σ, rfl⟩ := TopCat.Presheaf.exists_germ_eq S.X₂.obj z
  have hz' := hz
  change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map S.g.hom
    (TopCat.Presheaf.germ S.X₂.obj U x hxU σ) = 0 at hz'
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hz'
  have hz'' : TopCat.Presheaf.germ S.X₃.obj U x hxU
      (S.g.hom.app (op U) σ) = TopCat.Presheaf.germ S.X₃.obj U x hxU 0 := by
    rw [map_zero]
    exact hz'
  obtain ⟨W, hxW, iU, i0, heq⟩ :=
    TopCat.Presheaf.germ_eq S.X₃.obj x hxU hxU _ _ hz''
  have heq0 : S.X₃.obj.map iU.op (S.g.hom.app (op U) σ) = 0 := by
    rw [heq]
    exact map_zero _
  have hnat := S.g.hom.naturality iU.op
  have hpush := congrArg
    (fun m : S.X₂.obj.obj (op U) ⟶ S.X₃.obj.obj (op W) =>
      (ConcreteCategory.hom m) σ) hnat
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hpush
  rw [heq0] at hpush
  let σW := S.X₂.obj.map iU.op σ
  change Additive ((smoothSheaf (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ).presheaf.obj (op W)) at σW
  have hzeroW : (ConcreteCategory.hom (S.g.hom.app (op W))) σW = 0 := hpush
  have hunit : Additive.toMul ((S.g.hom.app (op W)) σW) =
      (1 : Units ((smoothSheafCommRing (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ).obj.obj (op W))) := by
    have h := congrArg Additive.toMul hzeroW
    convert h using 1
    rfl
  let sW : (smoothSheaf (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ).presheaf.obj (op W) :=
    Additive.toMul σW
  let fW : W → ℂ := sW
  have hsmooth : ContMDiff (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) ∞ sW :=
    smoothSheaf.contMDiff_section (IM := 𝓘(ℝ, Fin d → ℝ)) (I := 𝓘(ℝ, ℂ))
      (M := M) (N := ℂ) (U := op W) sW
  have hcont : Continuous fW := by
    change Continuous sW
    exact hsmooth.continuous
  have hexpW : ∀ y : W, Complex.exp (2 * Real.pi * Complex.I * fW y) = 1 := by
    intro y
    have hval : (((Additive.toMul ((S.g.hom.app (op W)) σW)).val).1 y : ℂ) = 1 := by
      have h := congrArg (fun u : Units
          ((smoothSheafCommRing (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ).obj.obj (op W)) =>
        (u.val.1 y : ℂ)) hunit
      convert h using 1
      rfl
    change (((Additive.toMul ((smoothExponential d M).hom.app (op W) σW)).val).1 y : ℂ) = 1
      at hval
    rw [smoothExponential_apply] at hval
    convert hval using 1
    rfl
  have hkernel := (smooth_exponential_kernel (E := Fin d → ℝ) (H := Fin d → ℝ)
    (I := 𝓘(ℝ, Fin d → ℝ)) (M := ↥W) (f := fW) hcont).1.mp hexpW
  obtain ⟨n, hn⟩ := hkernel.2 ⟨x, hxW⟩
  obtain ⟨S', hSopen, hxS, hconst⟩ := hkernel.1.exists_open ⟨x, hxW⟩
  have hVopen : IsOpen (Subtype.val '' S') := W.2.isOpenMap_subtypeVal S' hSopen
  let V : Opens M := ⟨Subtype.val '' S', hVopen⟩
  have hVW : V ≤ W := by
    rintro y ⟨z, hz, rfl⟩
    exact z.2
  have hxV : x ∈ V := ⟨⟨x, hxW⟩, hxS, rfl⟩
  have hconstn : ∀ y : V, fW (Set.inclusion hVW y) = (n : ℂ) := by
    intro y
    rcases y.2 with ⟨z, hz, hzy⟩
    have hinc : Set.inclusion hVW y = z := by
      apply Subtype.ext
      exact hzy.symm
    rw [hinc, hconst z hz, hn]
  let iVW : V ⟶ W := homOfLE hVW
  have hrest : S.X₂.obj.map iVW.op σW = Additive.ofMul (ContMDiffMap.const (n : ℂ)) := by
    change Additive.ofMul (ContMDiffMap.restrictAddMonoidHom
      (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) ℂ hVW (Additive.toMul σW)) =
        Additive.ofMul (ContMDiffMap.const (n : ℂ))
    apply congrArg Additive.ofMul
    ext y
    change fW (Set.inclusion hVW y) = (n : ℂ)
    exact hconstn y
  let J := Opens.grothendieckTopology (TopCat.of M)
  let Zpre := (Functor.const (Opens (TopCat.of M))ᵒᵖ).obj (AddCommGrpCat.of ℤ)
  have hleft : (smoothIntegerInclusion d M).hom.app (op V)
      ((toSheafify J Zpre).app (op V) n) = Additive.ofMul (ContMDiffMap.const (n : ℂ)) := by
    apply Additive.ext
    apply Subtype.ext
    funext y
    rw [smoothIntegerInclusion_apply]
    rfl
  have hsection : (smoothIntegerInclusion d M).hom.app (op V)
      ((toSheafify J Zpre).app (op V) n) = S.X₂.obj.map iVW.op σW :=
    hleft.trans hrest.symm
  let iVU : V ⟶ U := iVW ≫ iU
  have hcomp : S.X₂.obj.map iVU.op =
      S.X₂.obj.map iU.op ≫ S.X₂.obj.map iVW.op := by
    simp only [iVU, op_comp, S.X₂.obj.map_comp]
  have hmap : S.X₂.obj.map iVW.op σW = S.X₂.obj.map iVU.op σ := by
    rw [hcomp, ConcreteCategory.comp_apply]
  have hgerm : TopCat.Presheaf.germ S.X₂.obj V x hxV
        ((smoothIntegerInclusion d M).hom.app (op V)
          ((toSheafify J Zpre).app (op V) n)) =
      TopCat.Presheaf.germ S.X₂.obj U x hxU σ := by
    rw [hsection, hmap]
    exact TopCat.Presheaf.germ_res_apply S.X₂.obj iVU x hxV σ
  let F₁ := (TopCat.Sheaf.forget AddCommGrpCat (TopCat.of M)).obj S.X₁
  let F₂ := (TopCat.Sheaf.forget AddCommGrpCat (TopCat.of M)).obj S.X₂
  refine ⟨TopCat.Presheaf.germ F₁ V x hxV
      ((toSheafify J Zpre).app (op V) n), ?_⟩
  have hstalk := TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV
    ((TopCat.Sheaf.forget AddCommGrpCat (TopCat.of M)).map S.f)
    ((toSheafify J Zpre).app (op V) n)
  change (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      ((TopCat.Sheaf.forget AddCommGrpCat (TopCat.of M)).map S.f)))
      ((ConcreteCategory.hom (TopCat.Presheaf.germ F₁ V x hxV))
        ((ConcreteCategory.hom ((toSheafify J Zpre).app (op V))) n)) =
    (ConcreteCategory.hom (TopCat.Presheaf.germ F₂ U x hxU)) σ
  exact hstalk.trans hgerm

end HodgeAtoms
