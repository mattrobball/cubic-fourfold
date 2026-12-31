module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.AffineScheme
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.etale_local_atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_iso_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Any morphism from a quasi-compact scheme `U` to a stack in groupoids `S` equipped with a
smooth atlas `y` lifts to the atlas scheme `y.U` after passing to an affine étale surjective
cover `π : T ⟶ U`, up to a 2-isomorphism `schemeStackMap a ≫ y.map ≅ schemeStackMap π ≫ q`. -/
theorem exists_etale_chart_realizing
    (U : Scheme.{u}) [CompactSpace U]
    (S : StackInGroupoids.{u}) (y : SmoothAtlas S.toSchPseudofunctor)
    (q : (schemeStack U).toSchPseudofunctor ⟶ S.toSchPseudofunctor) :
    ∃ (T : Scheme.{u}) (_ : IsAffine T) (π : T ⟶ U)
      (_ : Etale π) (_ : Surjective π) (a : T ⟶ y.U),
      Nonempty ((show (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor from
          schemeStackMap a ≫ y.map) ≅
        (show (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor from
          schemeStackMap π ≫ q)) := by
  classical
  have bicat_iso : ∀ {𝒞 : Type (u + 2)} [Bicategory.{u + 1, u + 1} 𝒞]
      {B T W Y U S : 𝒞}
      (ι : B ⟶ T) (f : B ⟶ W) (a : T ⟶ Y) (s : W ⟶ Y) (π : T ⟶ U) (hW : W ⟶ U)
      (y : Y ⟶ S) (q : U ⟶ S),
      ι ≫ a = f ≫ s → ι ≫ π = f ≫ hW →
      Nonempty (s ≫ y ≅ hW ≫ q) →
      Nonempty (ι ≫ (a ≫ y) ≅ ι ≫ (π ≫ q)) := by
    intro 𝒞 _ B T W Y U S ι f a s π hW y q h1 h2 ⟨e⟩
    exact ⟨(α_ ι a y).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso h1) y ≪≫
      α_ f s y ≪≫
      Bicategory.whiskerLeftIso f e ≪≫
      (α_ f hW q).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso h2.symm) q ≪≫
      α_ ι π q⟩
  obtain ⟨W, hW, s, hEt, hsurj, -, -, hlift⟩ := y.etaleLocalAtlasLiftEta S q
  have haff : ∀ x : U, ∃ (R : CommRingCat.{u}) (f : Spec R ⟶ W x),
      IsOpenImmersion f ∧ ∃ w₀ : Spec R, (f ≫ hW x) w₀ = x := by
    intro x
    obtain ⟨w, hw⟩ := hsurj x
    obtain ⟨R, f, hf, ⟨w₀, hw₀⟩, -⟩ :=
      Scheme.exists_affine_mem_range_and_range_subset (U := (⊤ : (W x).Opens))
        (by trivial : w ∈ (⊤ : (W x).Opens))
    refine ⟨R, f, hf, w₀, ?_⟩
    rw [Scheme.Hom.comp_apply, hw₀, hw]
  choose Rx fx hfx_open wpt hwpt using haff
  have hEt_πx : ∀ x : U, Etale (fx x ≫ hW x) := by
    intro x
    have : IsOpenImmersion (fx x) := hfx_open x
    have : Etale (hW x) := hEt x
    exact inferInstance
  have hopen : ∀ x : U, IsOpen (Set.range (fx x ≫ hW x)) := by
    intro x
    have ⟨_, _, _⟩ := (Etale.iff_flat_and_formallyUnramified (f := fx x ≫ hW x)).mp (hEt_πx x)
    have : UniversallyOpen (fx x ≫ hW x) := UniversallyOpen.of_flat (fx x ≫ hW x)
    exact (Scheme.Hom.isOpenMap (fx x ≫ hW x)).isOpen_range
  have hcov : (Set.univ : Set U) ⊆ ⋃ x : U, Set.range (fx x ≫ hW x) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, wpt x, hwpt x⟩
  obtain ⟨F, hF⟩ :=
    isCompact_univ.elim_finite_subcover (fun x : U => Set.range (fx x ≫ hW x)) hopen hcov
  have : ∀ i : F, IsAffine (Spec (Rx i.1)) := fun _ => inferInstance
  have hAff : IsAffine (∐ fun i : F => Spec (Rx i.1)) := inferInstance
  have : IsZariskiLocalAtSource @Etale :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  have hEt_π : Etale (Limits.Sigma.desc (f := fun i : F => Spec (Rx i.1))
      (fun i : F => fx i.1 ≫ hW i.1)) :=
    IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (fun i : F => hEt_πx i.1)
  have hSurj_π : Surjective (Limits.Sigma.desc (f := fun i : F => Spec (Rx i.1))
      (fun i : F => fx i.1 ≫ hW i.1)) := ⟨fun u => by
    have hu : u ∈ ⋃ x ∈ F, Set.range (fx x ≫ hW x) := hF (Set.mem_univ u)
    simp only [Set.mem_iUnion, Set.mem_range] at hu
    obtain ⟨x, hx, t, ht⟩ := hu
    refine ⟨Limits.Sigma.ι (fun i : F => Spec (Rx i.1)) ⟨x, hx⟩ t, ?_⟩
    rw [← Scheme.Hom.comp_apply, Limits.Sigma.ι_comp_desc]
    exact ht⟩
  have hcomp : ∀ i : F,
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (Spec (Rx i.1))).toSchPseudofunctor) (G := S.toSchPseudofunctor))
        ((schemeStackMap (Limits.Sigma.ι (fun j : F => Spec (Rx j.1)) i) ≫
            (schemeStackMap (Limits.Sigma.desc (f := fun j : F => Spec (Rx j.1))
              (fun j : F => fx j.1 ≫ s j.1))).vcomp y.map) :
          (schemeStack (Spec (Rx i.1))).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
        ((schemeStackMap (Limits.Sigma.ι (fun j : F => Spec (Rx j.1)) i) ≫
            (schemeStackMap (Limits.Sigma.desc (f := fun j : F => Spec (Rx j.1))
              (fun j : F => fx j.1 ≫ hW j.1))).vcomp q) :
          (schemeStack (Spec (Rx i.1))).toSchPseudofunctor ⟶ S.toSchPseudofunctor)) := by
    intro i
    have h1 : (schemeStackMap (Limits.Sigma.ι (fun j : F => Spec (Rx j.1)) i) ≫
          schemeStackMap (Limits.Sigma.desc (f := fun j : F => Spec (Rx j.1))
            (fun j : F => fx j.1 ≫ s j.1)) :
          (schemeStack (Spec (Rx i.1))).toSchPseudofunctor ⟶
            (schemeStack y.U).toSchPseudofunctor) =
        schemeStackMap (fx i.1) ≫ schemeStackMap (s i.1) := by
      change (schemeStackMap _).vcomp (schemeStackMap _) =
        (schemeStackMap _).vcomp (schemeStackMap _)
      rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, Limits.Sigma.ι_comp_desc]
    have h2 : (schemeStackMap (Limits.Sigma.ι (fun j : F => Spec (Rx j.1)) i) ≫
          schemeStackMap (Limits.Sigma.desc (f := fun j : F => Spec (Rx j.1))
            (fun j : F => fx j.1 ≫ hW j.1)) :
          (schemeStack (Spec (Rx i.1))).toSchPseudofunctor ⟶
            (schemeStack U).toSchPseudofunctor) =
        schemeStackMap (fx i.1) ≫ schemeStackMap (hW i.1) := by
      change (schemeStackMap _).vcomp (schemeStackMap _) =
        (schemeStackMap _).vcomp (schemeStackMap _)
      rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, Limits.Sigma.ι_comp_desc]
    exact bicat_iso (𝒞 := SchPseudofunctor.{u})
      (schemeStackMap (Limits.Sigma.ι (fun j : F => Spec (Rx j.1)) i))
      (schemeStackMap (fx i.1))
      (schemeStackMap (Limits.Sigma.desc (f := fun j : F => Spec (Rx j.1))
        (fun j : F => fx j.1 ≫ s j.1)))
      (schemeStackMap (s i.1))
      (schemeStackMap (Limits.Sigma.desc (f := fun j : F => Spec (Rx j.1))
        (fun j : F => fx j.1 ≫ hW j.1)))
      (schemeStackMap (hW i.1))
      y.map q h1 h2 (hlift i.1)
  obtain ⟨m, -⟩ := coproduct_strongTrans_iso_ofComponents_general
    (fun i : F => Spec (Rx i.1))
    ((schemeStackMap (Limits.Sigma.desc (f := fun j : F => Spec (Rx j.1))
      (fun j : F => fx j.1 ≫ s j.1))).vcomp y.map)
    ((schemeStackMap (Limits.Sigma.desc (f := fun j : F => Spec (Rx j.1))
      (fun j : F => fx j.1 ≫ hW j.1))).vcomp q)
    (fun i => Classical.choice (hcomp i))
  exact ⟨∐ (fun i : F => Spec (Rx i.1)), hAff,
    Limits.Sigma.desc (f := fun j : F => Spec (Rx j.1)) (fun j : F => fx j.1 ≫ hW j.1),
    hEt_π, hSurj_π,
    Limits.Sigma.desc (f := fun j : F => Spec (Rx j.1)) (fun j : F => fx j.1 ≫ s j.1),
    ⟨m⟩⟩

end HodgeAtoms.Stack
