module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_mayer_vietoris
import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_surj
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.param_component
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public section

open CategoryTheory

namespace HodgeAtoms

/-- If a linear map into a direct sum is injective and its image is the kernel of a map `g`, then
every pair on which `g` vanishes comes from exactly one element. -/
@[blueprint "module_exists_unique_of_exact"]
theorem moduleCat_existsUnique_of_exact {X A B W : ModuleCat.{0} ℂ} (f : X ⟶ A ⊞ B)
    (g : A ⊞ B ⟶ W) (hex : ∀ z, g.hom z = 0 → ∃ x, f.hom x = z)
    (hf : Function.Injective f.hom) (a : A) (b : B)
    (h : (Limits.biprod.inl ≫ g).hom a + (Limits.biprod.inr ≫ g).hom b = 0) :
    ∃! x, (f ≫ Limits.biprod.fst).hom x = a ∧ (f ≫ Limits.biprod.snd).hom x = b := by
  have htot : ∀ z : ↥(A ⊞ B), (Limits.biprod.inl : A ⟶ A ⊞ B).hom
        ((Limits.biprod.fst : A ⊞ B ⟶ A).hom z) +
      (Limits.biprod.inr : B ⟶ A ⊞ B).hom ((Limits.biprod.snd : A ⊞ B ⟶ B).hom z) = z :=
    fun z => ConcreteCategory.congr_hom (Limits.biprod.total (X := A) (Y := B)) z
  have h1 : (Limits.biprod.fst : A ⊞ B ⟶ A).hom ((Limits.biprod.inl : A ⟶ A ⊞ B).hom a +
      (Limits.biprod.inr : B ⟶ A ⊞ B).hom b) = a := by
    have e1 : (Limits.biprod.fst : A ⊞ B ⟶ A).hom ((Limits.biprod.inl : A ⟶ A ⊞ B).hom a) = a :=
      ConcreteCategory.congr_hom (Limits.biprod.inl_fst (X := A) (Y := B)) a
    have e2 : (Limits.biprod.fst : A ⊞ B ⟶ A).hom ((Limits.biprod.inr : B ⟶ A ⊞ B).hom b) = 0 :=
      ConcreteCategory.congr_hom (Limits.biprod.inr_fst (X := A) (Y := B)) b
    rw [map_add, e1, e2, add_zero]
  have h2 : (Limits.biprod.snd : A ⊞ B ⟶ B).hom ((Limits.biprod.inl : A ⟶ A ⊞ B).hom a +
      (Limits.biprod.inr : B ⟶ A ⊞ B).hom b) = b := by
    have e1 : (Limits.biprod.snd : A ⊞ B ⟶ B).hom ((Limits.biprod.inl : A ⟶ A ⊞ B).hom a) = 0 :=
      ConcreteCategory.congr_hom (Limits.biprod.inl_snd (X := A) (Y := B)) a
    have e2 : (Limits.biprod.snd : A ⊞ B ⟶ B).hom ((Limits.biprod.inr : B ⟶ A ⊞ B).hom b) = b :=
      ConcreteCategory.congr_hom (Limits.biprod.inr_snd (X := A) (Y := B)) b
    rw [map_add, e1, e2, zero_add]
  obtain ⟨x, hx⟩ := hex ((Limits.biprod.inl : A ⟶ A ⊞ B).hom a +
    (Limits.biprod.inr : B ⟶ A ⊞ B).hom b) (by rw [map_add]; exact h)
  refine ⟨x, ⟨?_, ?_⟩, fun y hy => hf ?_⟩
  · change (Limits.biprod.fst : A ⊞ B ⟶ A).hom (f.hom x) = a
    rw [hx, h1]
  · change (Limits.biprod.snd : A ⊞ B ⟶ B).hom (f.hom x) = b
    rw [hx, h2]
  · have hy1 : (Limits.biprod.fst : A ⊞ B ⟶ A).hom (f.hom y) = a := hy.1
    have hy2 : (Limits.biprod.snd : A ⊞ B ⟶ B).hom (f.hom y) = b := hy.2
    rw [← htot (f.hom y), hy1, hy2, hx]

/-- Mayer-Vietoris gluing in degree zero: pairs of degree-zero classes on two open sets covering
the space that agree on the intersection come from exactly one class. -/
@[blueprint "mayer_vietoris_gluing_zero"]
theorem existsUnique_singularCohomologyMayerVietoris_zero {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (α : ↥((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0))
    (β : ↥((TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0))
    (hagree : (TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)) 0).hom α =
      (TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)) 0).hom β) :
    ∃! γ : ↥(X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0),
      (TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal U)) 0).hom γ = α ∧
        (TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal V)) 0).hom γ =
          β := by
  haveI := TopCat.mono_singularCohomologyMayerVietorisToBiprod_zero (ModuleCat.of ℂ ℂ) ℂ
    (ModuleCat.of ℂ ℂ) hU hV hUV
  have key := moduleCat_existsUnique_of_exact
    (TopCat.singularCohomologyMayerVietorisToBiprod (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) U V 0)
    (TopCat.singularCohomologyMayerVietorisFromBiprod (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
      U V 0)
    (fun z hz => (ShortComplex.moduleCat_exact_iff _).1
      (TopCat.singularCohomologyMayerVietoris_exact₂ (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
        hU hV hUV 0) z hz)
    ((ModuleCat.mono_iff_injective _).1 inferInstance) α β (by
      rw [TopCat.inl_singularCohomologyMayerVietorisFromBiprod,
        TopCat.inr_singularCohomologyMayerVietorisFromBiprod]
      change (TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)) 0).hom α +
        -(TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)) 0).hom β = 0
      rw [hagree, add_neg_cancel])
  rw [TopCat.singularCohomologyMayerVietorisToBiprod_fst,
    TopCat.singularCohomologyMayerVietorisToBiprod_snd] at key
  exact key

/-- Mayer-Vietoris gluing for two open embeddings covering a space, whose images meet in the image
of a third space `W`. A pair of classes in degree `d` agreeing on `W` comes from exactly one class,
provided that every class on `W` in the degree before `d` extends to the first piece. -/
@[blueprint "open_embedding_gluing"]
theorem existsUnique_singularCohomology_of_openEmbeddings {X A B W : TopCat.{0}}
    (f : A ⟶ X) (g : B ⟶ X) (p : W ⟶ A) (q : W ⟶ B)
    (hf : Topology.IsOpenEmbedding ⇑f.hom) (hg : Topology.IsOpenEmbedding ⇑g.hom)
    (hpf : Topology.IsOpenEmbedding ⇑(p ≫ f).hom) (hcomm : p ≫ f = q ≫ g)
    (hcover : Set.range ⇑f.hom ∪ Set.range ⇑g.hom = Set.univ)
    (hinter : Set.range ⇑(p ≫ f).hom = Set.range ⇑f.hom ∩ Set.range ⇑g.hom) (d : ℕ)
    (hsurj : ∀ j, j + 1 = d →
      ∀ w : ↥(W.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j),
        ∃ u : ↥(A.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j),
          (TopCat.singularCohomologyMap p j).hom u = w)
    (α : ↥(A.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (β : ↥(B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (hagree : (TopCat.singularCohomologyMap p d).hom α =
      (TopCat.singularCohomologyMap q d).hom β) :
    ∃! γ : ↥(X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d),
      (TopCat.singularCohomologyMap f d).hom γ = α ∧
        (TopCat.singularCohomologyMap g d).hom γ = β := by
  let eU : ↥A ≃ₜ ↥(Set.range ⇑f.hom) := hf.isEmbedding.toHomeomorph
  let eV : ↥B ≃ₜ ↥(Set.range ⇑g.hom) := hg.isEmbedding.toHomeomorph
  let eW : ↥W ≃ₜ ↥(Set.range ⇑f.hom ∩ Set.range ⇑g.hom) :=
    hpf.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hinter)
  let mU : A ⟶ TopCat.of ↥(Set.range ⇑f.hom) := TopCat.ofHom ⟨⇑eU, eU.continuous_toFun⟩
  let mV : B ⟶ TopCat.of ↥(Set.range ⇑g.hom) := TopCat.ofHom ⟨⇑eV, eV.continuous_toFun⟩
  let mW : W ⟶ TopCat.of ↥(Set.range ⇑f.hom ∩ Set.range ⇑g.hom) :=
    TopCat.ofHom ⟨⇑eW, eW.continuous_toFun⟩
  have cU : mU ≫ TopCat.ofHom (ContinuousMap.subtypeVal (Set.range ⇑f.hom)) = f := rfl
  have cV : mV ≫ TopCat.ofHom (ContinuousMap.subtypeVal (Set.range ⇑g.hom)) = g := rfl
  have cL : mW ≫ TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left) = p ≫ mU :=
    TopCat.hom_ext (ContinuousMap.ext fun w => Subtype.ext rfl)
  have cR : mW ≫ TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right) = q ≫ mV :=
    TopCat.hom_ext (ContinuousMap.ext fun w => Subtype.ext (ConcreteCategory.congr_hom hcomm w))
  have iU : ∀ n, Function.Injective (TopCat.singularCohomologyMap mU n).hom := fun n =>
    Function.LeftInverse.injective (fun y => singularCohomologyMap_homeomorph_apply_symm eU n y)
  have iV : ∀ n, Function.Injective (TopCat.singularCohomologyMap mV n).hom := fun n =>
    Function.LeftInverse.injective (fun y => singularCohomologyMap_homeomorph_apply_symm eV n y)
  have iW : ∀ n, Function.Injective (TopCat.singularCohomologyMap mW n).hom := fun n =>
    Function.LeftInverse.injective (fun y => singularCohomologyMap_homeomorph_apply_symm eW n y)
  have sU : ∀ n, Function.Surjective (TopCat.singularCohomologyMap mU n).hom := fun n x =>
    ⟨_, singularCohomologyMap_homeomorph_symm_apply eU n x⟩
  have sV : ∀ n, Function.Surjective (TopCat.singularCohomologyMap mV n).hom := fun n x =>
    ⟨_, singularCohomologyMap_homeomorph_symm_apply eV n x⟩
  have hfγ : ∀ γ : ↥(X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d),
      (TopCat.singularCohomologyMap f d).hom γ =
      (TopCat.singularCohomologyMap mU d).hom ((TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.subtypeVal (Set.range ⇑f.hom))) d).hom γ) := fun γ => by
    rw [← TopCat.singularCohomologyMap_comp_apply, cU]
  have hgγ : ∀ γ : ↥(X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d),
      (TopCat.singularCohomologyMap g d).hom γ =
      (TopCat.singularCohomologyMap mV d).hom ((TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.subtypeVal (Set.range ⇑g.hom))) d).hom γ) := fun γ => by
    rw [← TopCat.singularCohomologyMap_comp_apply, cV]
  have hL : ∀ (n : ℕ) (u : ↥((TopCat.of ↥(Set.range ⇑f.hom)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)),
      (TopCat.singularCohomologyMap mW n).hom ((TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)) n).hom u) =
      (TopCat.singularCohomologyMap p n).hom ((TopCat.singularCohomologyMap mU n).hom u) :=
    fun n u => by
      rw [← TopCat.singularCohomologyMap_comp_apply, cL, ← TopCat.singularCohomologyMap_comp_apply]
  have hR : ∀ (n : ℕ) (u : ↥((TopCat.of ↥(Set.range ⇑g.hom)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)),
      (TopCat.singularCohomologyMap mW n).hom ((TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)) n).hom u) =
      (TopCat.singularCohomologyMap q n).hom ((TopCat.singularCohomologyMap mV n).hom u) :=
    fun n u => by
      rw [← TopCat.singularCohomologyMap_comp_apply, cR, ← TopCat.singularCohomologyMap_comp_apply]
  obtain ⟨α', hα'⟩ := sU d α
  obtain ⟨β', hβ'⟩ := sV d β
  have hag : (TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)) d).hom α' =
      (TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)) d).hom β' :=
    iW d ((hL d α').trans ((congrArg _ hα').trans (hagree.trans
      ((congrArg _ hβ').symm.trans (hR d β').symm))))
  have MV : ∃! γ : ↥(X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d),
      (TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.subtypeVal (Set.range ⇑f.hom))) d).hom γ = α' ∧
        (TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.subtypeVal (Set.range ⇑g.hom))) d).hom γ = β' := by
    clear hfγ hgγ hα' hβ' hagree
    cases d with
    | zero =>
      exact existsUnique_singularCohomologyMayerVietoris_zero hf.isOpen_range hg.isOpen_range
        hcover α' β' hag
    | succ j =>
      refine existsUnique_singularCohomologyMayerVietoris hf.isOpen_range hg.isOpen_range
        hcover (fun w => ?_) hag
      obtain ⟨u, hu⟩ := hsurj j rfl ((TopCat.singularCohomologyMap mW j).hom w)
      obtain ⟨u', hu'⟩ := sU j u
      exact ⟨u', iW j ((hL j u').trans ((congrArg _ hu').trans hu))⟩
  refine (existsUnique_congr fun γ => and_congr ⟨fun h => ?_, fun h => iU d ?_⟩
    ⟨fun h => ?_, fun h => iV d ?_⟩).1 MV
  · rw [hfγ, h, hα']
  · rw [← hfγ, h, hα']
  · rw [hgγ, h, hβ']
  · rw [← hgγ, h, hβ']

end HodgeAtoms
