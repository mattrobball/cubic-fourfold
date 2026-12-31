module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_charts_coversTop
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.frame_open_cover
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.sections_from_frame
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_etale_global_sections.implementation
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Étale-local frames of a Cartesian finite locally free module of constant rank `ρ` on a
Deligne–Mumford stack `Y`: there is a family of objects `X i` of the small étale site covering
the terminal object, and on each `X i` there are `ρ` compatible global sections whose values at
every scheme point of `X i`, pulled back along every morphism of test objects into that point,
form a basis of the module of `F` there. -/
@[blueprint "def.locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame"]
theorem stackFiniteLocallyFree_exists_etaleLocalFrame {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (F : StackFiniteLocallyFreeModule Y) (ρ : ℕ)
    (hF : ∀ (x : Y.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ) :
    ∃ (I : Type (u + 1)) (X : I → AlgebraicSpaceEtaleObject Y.toSchPseudofunctor),
      (etaleTopology Y.toSchPseudofunctor).CoversTop X ∧
      ∀ i, ∃ s : Fin ρ → ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier (X i)),
        ∀ (j : (X i).V.obj.Elements) (x : Y.toSchPseudofunctor.CoGrothendieck)
          (φ : x ⟶ etaleElemToCoGroth (X i) j),
          ∃ b : Module.Basis (Fin ρ)
              ((TauCeti.SheafOfModules.ringCatSheaf
                (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.obj (op x))
              (F.carrier.val.obj (op x)),
            ∀ k, b k = (F.carrier.val.map φ.op).hom ((s k).1 j) := by
  classical
  -- Step 1: an étale surjective atlas of `Y` by a scheme.
  obtain ⟨U₀, p₀, hEt₀, hSurj₀⟩ := hY.exists_etale_atlas
  -- Step 2: frame the pullback over the atlas point by an open cover of `U₀`.
  obtain ⟨𝒰, hframes⟩ := frame_open_cover
    (F.pullback ⟨U₀, (p₀.app (.mk (Opposite.op U₀))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U₀ ⟶ U₀)) from ⟨⟨𝟙 U₀⟩⟩)⟩) ρ
    ((FiniteLocallyFreeSheaf.isConstantRank_iff _ ρ).mpr (hF _))
  refine ⟨𝒰.I₀, fun j => atlasOpenChart U₀ p₀ hEt₀ (𝒰.X j) (𝒰.f j) (𝒰.map_prop j),
    atlas_open_charts_coversTop hY U₀ p₀ hEt₀ hSurj₀ 𝒰.I₀ 𝒰.X 𝒰.f
      (fun j => 𝒰.map_prop j) 𝒰.exists_eq, fun j => ?_⟩
  -- Step 3: sections from the frame on each chart's base.
  obtain ⟨I, hI, hcard, eIso⟩ := hframes j
  have hFI : Finite I := hI
  have hFintype : Fintype I := Fintype.ofFinite I
  have hcardF : Fintype.card I = ρ := by
    rw [← Nat.card_eq_fintype_card]
    exact hcard
  have eEquiv : I ≃ Fin ρ := (Fintype.equivFin I).trans (Equiv.cast (congrArg Fin hcardF))
  exact sections_from_frame F ρ U₀ p₀ hEt₀ (𝒰.X j) (𝒰.f j) (𝒰.map_prop j) I hFI eEquiv eIso

end HodgeAtoms.Stack
