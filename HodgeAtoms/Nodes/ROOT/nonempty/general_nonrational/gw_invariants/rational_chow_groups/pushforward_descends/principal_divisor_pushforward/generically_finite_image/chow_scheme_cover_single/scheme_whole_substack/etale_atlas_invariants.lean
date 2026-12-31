module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Properties
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.etale_of_etale_on_etale_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_site_cohomology.scheme_etale_comparison.scheme_etale_category_equivalence.essentially_surjective.etale_of_etale_on_etale_presentation.etale_surjective_precomposition_cancellation

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Étale surjective scheme atlases of the stack of an integral scheme are reduced and have the
same topological Krull dimension as the scheme. -/
@[blueprint "scheme_whole_substack.etale_atlas_invariants"]
theorem schemeWholeSubstack_etaleAtlasInvariants {S : Scheme.{u}} [IsIntegral S]
    (U : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack U) (schemeStack S))
    (hE : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hS : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    IsReduced U ∧ topologicalKrullDim U = topologicalKrullDim S := by
  let t : (schemeStack S).toSchPseudofunctor.StrongTrans
      (schemeStack S).toSchPseudofunctor := Pseudofunctor.StrongTrans.id _
  have hEt_rep := hE.2.2 S t
  have hSurj_rep := hS.2.2 S t
  rcases hEt_rep with ⟨Rₑ, hRₑ⟩
  rcases hSurj_rep with ⟨Rₛ, hRₛ⟩
  let f : U ⟶ S := yoneda.preimage (homOfStrongTrans p)
  have hf : yoneda.map f = homOfStrongTrans p := yoneda.map_preimage _
  have ht : homOfStrongTrans t = 𝟙 (yoneda.obj S) := by
    ext b x
    rfl
  have hpull : IsPullback (yoneda.map (Limits.pullback.fst f (𝟙 S)))
      (yoneda.map (Limits.pullback.snd f (𝟙 S)))
      (homOfStrongTrans p) (homOfStrongTrans t) := by
    rw [← hf, ht]
    exact (IsPullback.of_hasPullback f (𝟙 S)).map yoneda
  obtain ⟨R₀, e₀, hbase₀⟩ := exists_spaceRep_toBase_eq
    (X := AlgSpace.ofScheme.obj U) (Y := AlgSpace.ofScheme.obj S)
    (m := p) (t := t) (P := yoneda.obj (Limits.pullback f (𝟙 S)))
    (IsAlgebraicSpace.yoneda_obj (Limits.pullback f (𝟙 S)))
    (p₁ := yoneda.map (Limits.pullback.fst f (𝟙 S)))
    (p₂ := yoneda.map (Limits.pullback.snd f (𝟙 S))) hpull
  obtain ⟨πₑ, hπₑ⟩ := (holdsViaSome_iff_exists Rₑ.toBase).mp hRₑ
  obtain ⟨πₛ, hπₛ⟩ := (holdsViaSome_iff_exists Rₛ.toBase).mp hRₛ
  obtain ⟨eₑ, heₑ⟩ := space_representation_iso_over_base Rₑ R₀
  obtain ⟨eₛ, heₛ⟩ := space_representation_iso_over_base Rₛ R₀
  let e₀' : R₀.space ≅ yoneda.obj (Limits.pullback f (𝟙 S)) := eqToIso e₀
  let θₑ : Rₑ.space ≅ yoneda.obj (Limits.pullback f (𝟙 S)) := eₑ ≪≫ e₀'
  let θₛ : Rₛ.space ≅ yoneda.obj (Limits.pullback f (𝟙 S)) := eₛ ≪≫ e₀'
  let πₑP : EtalePresentation (yoneda.obj (Limits.pullback f (𝟙 S))) :=
    ⟨πₑ.U, πₑ.a ≫ θₑ.hom, πₑ.isEtaleAtlas.comp_iso θₑ⟩
  let πₛP : EtalePresentation (yoneda.obj (Limits.pullback f (𝟙 S))) :=
    ⟨πₛ.U, πₛ.a ≫ θₛ.hom, πₛ.isEtaleAtlas.comp_iso θₛ⟩
  have hmapₑ : πₑP.a ≫ yoneda.map (Limits.pullback.snd f (𝟙 S)) =
      πₑ.a ≫ Rₑ.toBase := by
    dsimp [πₑP, θₑ, e₀']
    calc
      _ = πₑ.a ≫ (eₑ.hom ≫ (eqToHom e₀ ≫ yoneda.map (Limits.pullback.snd f (𝟙 S)))) := by
        simp [Category.assoc]
      _ = πₑ.a ≫ (eₑ.hom ≫ R₀.toBase) := by rw [← hbase₀]
      _ = πₑ.a ≫ Rₑ.toBase := by
        exact congrArg (fun g => πₑ.a ≫ g) heₑ
  have hmapₛ : πₛP.a ≫ yoneda.map (Limits.pullback.snd f (𝟙 S)) =
      πₛ.a ≫ Rₛ.toBase := by
    dsimp [πₛP, θₛ, e₀']
    calc
      _ = πₛ.a ≫ (eₛ.hom ≫ (eqToHom e₀ ≫ yoneda.map (Limits.pullback.snd f (𝟙 S)))) := by
        simp [Category.assoc]
      _ = πₛ.a ≫ (eₛ.hom ≫ R₀.toBase) := by rw [← hbase₀]
      _ = πₛ.a ≫ Rₛ.toBase := by
        exact congrArg (fun g => πₛ.a ≫ g) heₛ
  have hEtComp : Etale (yoneda.preimage
      (πₑP.a ≫ yoneda.map (Limits.pullback.snd f (𝟙 S)))) := by
    rw [hmapₑ]
    exact hπₑ
  have hEtPres : MorphismProperty.presheaf @Etale
      (πₑP.a ≫ yoneda.map (Limits.pullback.snd f (𝟙 S))) := by
    rw [← yoneda.map_preimage (πₑP.a ≫ yoneda.map (Limits.pullback.snd f (𝟙 S)))]
    exact MorphismProperty.relative_map (F := yoneda) hEtComp
  have hsndEt : Etale (Limits.pullback.snd f (𝟙 S)) :=
    etale_of_etale_on_etale_presentation _ πₑP hEtPres
  let vₛ : πₛ.U ⟶ Limits.pullback f (𝟙 S) := yoneda.preimage πₛP.a
  have hvₛ : yoneda.map vₛ = πₛP.a := yoneda.map_preimage _
  have hpreₛ : yoneda.preimage
      (πₛP.a ≫ yoneda.map (Limits.pullback.snd f (𝟙 S))) =
      vₛ ≫ Limits.pullback.snd f (𝟙 S) := by
    rw [← hvₛ, ← Functor.map_comp, yoneda.preimage_map]
  have hcompSurj : Surjective (vₛ ≫ Limits.pullback.snd f (𝟙 S)) := by
    rw [← hpreₛ, hmapₛ]
    exact hπₛ
  have hsndSurj : Surjective (Limits.pullback.snd f (𝟙 S)) := by
    letI : Surjective (vₛ ≫ Limits.pullback.snd f (𝟙 S)) := hcompSurj
    exact Surjective.of_comp vₛ (Limits.pullback.snd f (𝟙 S))
  have hcond : Limits.pullback.fst f (𝟙 S) ≫ f =
      Limits.pullback.snd f (𝟙 S) := Limits.pullback.condition
  have hfSurj : Surjective f := by
    haveI : Surjective (Limits.pullback.fst f (𝟙 S) ≫ f) := by
      rw [hcond]
      exact hsndSurj
    exact Surjective.of_comp (Limits.pullback.fst f (𝟙 S)) f
  have hfstIso : IsIso (Limits.pullback.fst f (𝟙 S)) :=
    (IsPullback.of_hasPullback f (𝟙 S)).isIso_fst_of_isIso (by infer_instance)
  letI : IsIso (Limits.pullback.fst f (𝟙 S)) := hfstIso
  have hfstEt : Etale (Limits.pullback.fst f (𝟙 S)) := inferInstance
  have hfstSurj : Surjective (Limits.pullback.fst f (𝟙 S)) := inferInstance
  have hcompEt : Etale (Limits.pullback.fst f (𝟙 S) ≫ f) := by
    rw [hcond]
    exact hsndEt
  have hfEt : Etale f :=
    SmoothArtin.etale_surjective_precomposition_cancellation
      (Limits.pullback.fst f (𝟙 S)) f hfstEt hfstSurj hcompEt
  have hdim : topologicalKrullDim U = topologicalKrullDim S := by
    letI : Etale f := hfEt
    letI : Surjective f := hfSurj
    exact Scheme.Hom.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite f
  have hredU : IsReduced U := by
    letI : Etale f := hfEt
    letI : IsReduced S := isReduced_of_isIntegral S
    exact Scheme.Hom.isReduced_of_smooth f
  exact ⟨hredU, hdim⟩

end HodgeAtoms.Stack
