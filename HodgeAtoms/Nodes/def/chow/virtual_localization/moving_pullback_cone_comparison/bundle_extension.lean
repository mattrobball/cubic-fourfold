module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import HodgeAtoms.Nodes.«def».stack_layer.stack_module_of_fppf_local
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.dense_extension

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Extend a Cartesian bundle given on the full subcategory of tests satisfying
a pullback-stable property, for example triviality of the atlas torsor. -/
theorem exists_stackBundle_of_covering_sieve
    {X : StackInGroupoids.{u}}
    (P : ObjectProperty X.toSchPseudofunctor.CoGrothendieck)
    (stable : ∀ ⦃x y⦄, (x ⟶ y) → P y → P x)
    (cover : ∀ x, ∃ (y : P.FullSubcategory) (f : P.ι.obj y ⟶ x),
      Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base)
    (r : ℕ)
    (N : PresheafOfModules.{u} (P.ι.op ⋙ (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj))
    (hN : Presheaf.IsSheaf (P.ι.inducedTopology
      ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology)) N.presheaf)
    (chart : ∀ (y : X.toSchPseudofunctor.CoGrothendieck) (hy : P y),
      ∃ L : FiniteLocallyFreeSheaf y.base, (∀ s, L.rank s = r) ∧
        Nonempty ((PresheafOfModules.pushforward₀
          (P.lift (Over.forget y) (fun z => stable z.hom hy)) _).obj N ≅
          (PresheafOfModules.pushforward₀ (Over.post
            (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := y)) _).obj
              L.obj.bigPresheaf)) :
    ∃ E : StackFiniteLocallyFreeModule X,
      (∀ x s, (E.pullback x).rank s = r) ∧
      Nonempty ((PresheafOfModules.pushforward₀ P.ι _).obj E.carrier.val ≅ N) := by
  let K := (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
    Scheme.fppfTopology
  let J := P.ι.inducedTopology K
  let R := TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)
  have cov : ∀ x, ∃ (y : P.FullSubcategory) (m : P.ι.obj y ⟶ x),
      Sieve.generate (Presieve.singleton m) ∈ K x := by
    intro x
    obtain ⟨y, m, hf, hp, hs⟩ := cover x
    refine ⟨y, m, Functor.mem_restrictedTopology_of_functorPushforward_mem ?_⟩
    have h : Presieve.ofArrows (fun _ : PUnit.{u + 1} => y.obj.base) (fun _ => m.base) ∈
        Scheme.fppfPrecoverage x.base :=
      (Scheme.ofArrows_mem_precoverage_iff _).mpr
        ⟨fun t => ⟨PUnit.unit, hs.surj t⟩, fun _ => ⟨hf, hp⟩⟩
    refine Scheme.fppfTopology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck h)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact ⟨_, m, 𝟙 _, Sieve.le_generate _ _ _ (Presieve.singleton_self m),
      (Category.id_comp _).symm⟩
  haveI : P.ι.IsCoverDense K := ⟨fun x => by
    obtain ⟨y, m, hm⟩ := cov x
    refine K.superset_covering ?_ hm
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨⟩
    exact Presieve.in_coverByImage P.ι m⟩
  let N' : SheafOfModules.{u} ((P.ι.sheafPushforwardContinuous RingCat.{u} J K).obj R) :=
    ⟨N, hN⟩
  obtain ⟨M, ⟨e⟩⟩ := exists_moduleExtension_of_singleton_covers J K P.ι cov R N'
  let eN : (PresheafOfModules.pushforward₀ P.ι _).obj M.val ≅ N :=
    (SheafOfModules.forget _).mapIso e
  suffices ∃ E : StackFiniteLocallyFreeModule X, E.carrier = M ∧
      ∀ x s, (E.pullback x).rank s = r by
    obtain ⟨E, rfl, hr⟩ := this
    exact ⟨E, hr, ⟨eN⟩⟩
  apply exists_stackFiniteLocallyFree_of_fppf_local r M
  intro x
  obtain ⟨y, m, hf, hp, hs⟩ := cover x
  obtain ⟨L, hr, ⟨eL⟩⟩ := chart y.obj y.property
  refine ⟨PUnit.{u + 1}, fun _ => y.obj, fun _ => m, fun _ => L,
    (Scheme.ofArrows_mem_precoverage_iff _).mpr
      ⟨fun t => ⟨PUnit.unit, hs.surj t⟩, fun _ => ⟨hf, hp⟩⟩, fun _ => hr, fun _ => ?_⟩
  let V := P.lift (Over.forget y.obj) (fun z => stable z.hom y.property)
  exact ⟨(PresheafOfModules.pushforward₀ V _).mapIso eN ≪≫ eL⟩

end HodgeAtoms.Stack
