module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».analytic_line_linearization
public import HodgeAtoms.Nodes.«def».analytic_line_linearization.lift_nonempty_part1
import HodgeAtoms.Nodes.«def».analytic_line_linearization.transition_cocycle
import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points.api
import HodgeAtoms.Nodes.«def».pullback_trivialization_generator
import HodgeAtoms.Nodes.Concepts.AnalyticProductCompatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x
import TauCeti.AlgebraicGeometry.Modules.Sheaf

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open Bundle TopologicalSpace Opposite
open scoped MonObj
open scoped Topology

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- The cocycle law of a linearization, read on frames: for a linearization of a sheaf `E`
for an action of a group object `G`, with `a`, `q` the action and projection and `m`, `b`, `r`
the three maps `G × G × X → G × X`, the transition units `c i j` of the pullback isomorphism
satisfy `m^* c i k = b^* c j k * r^* c i j`. Stated for any `G`, so that the cocycle field of
the linearization is used where no concrete group needs unfolding. -/
private theorem linearizationTransitionCocycle {B : Scheme} {G : Over B} [GrpObj G]
    {X : Scheme} {p : X ⟶ B} [ModObj G (Over.mk p)] {E : X.Modules}
    (lin : CoherentLinearizationGeneral (G := G) p E)
    {I : Type*} (U : I → X.Opens) (s : ∀ i, Γ(E, U i))
    (hcancel : ∀ i {W : ((Over.forget B).obj ((G ⊗ G) ⊗ Over.mk p)).Opens}
      (hW : W ≤ ((Over.forget B).map ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p))) ≫ (Over.forget B).map (snd G (Over.mk p))) ⁻¹ᵁ U i)
      (α β : Γ((Over.forget B).obj ((G ⊗ G) ⊗ Over.mk p), W)),
      α • ((Over.forget B).map ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p))) ≫ (Over.forget B).map (snd G (Over.mk p))).pullbackSectionsLE E (U i) W hW (s i) =
        β • ((Over.forget B).map ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p))) ≫ (Over.forget B).map (snd G (Over.mk p))).pullbackSectionsLE E (U i) W hW (s i) → α = β)
    (c : ∀ i j, Γ((Over.forget B).obj (G ⊗ Over.mk p),
      ((Over.forget B).map (snd G (Over.mk p))) ⁻¹ᵁ U i ⊓ ((Over.forget B).map (ModObj.smul (M := G) (X := Over.mk p))) ⁻¹ᵁ U j))
    (hc : ∀ i j, lin.pullbackIso.hom.app (((Over.forget B).map (snd G (Over.mk p))) ⁻¹ᵁ U i ⊓ ((Over.forget B).map (ModObj.smul (M := G) (X := Over.mk p))) ⁻¹ᵁ U j)
        (((Over.forget B).map (ModObj.smul (M := G) (X := Over.mk p))).pullbackSectionsLE E (U j)
          (((Over.forget B).map (snd G (Over.mk p))) ⁻¹ᵁ U i ⊓ ((Over.forget B).map (ModObj.smul (M := G) (X := Over.mk p))) ⁻¹ᵁ U j) inf_le_right (s j)) =
      c i j • ((Over.forget B).map (snd G (Over.mk p))).pullbackSectionsLE E (U i)
        (((Over.forget B).map (snd G (Over.mk p))) ⁻¹ᵁ U i ⊓ ((Over.forget B).map (ModObj.smul (M := G) (X := Over.mk p))) ⁻¹ᵁ U j) inf_le_left (s i))
    (i j k : I) {W : ((Over.forget B).obj ((G ⊗ G) ⊗ Over.mk p)).Opens}
    (hWm : W ≤ ((Over.forget B).map (μ[G] ▷ (Over.mk p))) ⁻¹ᵁ (((Over.forget B).map (snd G (Over.mk p))) ⁻¹ᵁ U i ⊓ ((Over.forget B).map (ModObj.smul (M := G) (X := Over.mk p))) ⁻¹ᵁ U k))
    (hWb : W ≤ ((Over.forget B).map ((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p)))) ⁻¹ᵁ (((Over.forget B).map (snd G (Over.mk p))) ⁻¹ᵁ U j ⊓ ((Over.forget B).map (ModObj.smul (M := G) (X := Over.mk p))) ⁻¹ᵁ U k))
    (hWr : W ≤ ((Over.forget B).map ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p)))) ⁻¹ᵁ (((Over.forget B).map (snd G (Over.mk p))) ⁻¹ᵁ U i ⊓ ((Over.forget B).map (ModObj.smul (M := G) (X := Over.mk p))) ⁻¹ᵁ U j)) :
    ((Over.forget B).map (μ[G] ▷ (Over.mk p))).appLE (((Over.forget B).map (snd G (Over.mk p))) ⁻¹ᵁ U i ⊓ ((Over.forget B).map (ModObj.smul (M := G) (X := Over.mk p))) ⁻¹ᵁ U k) W hWm (c i k) =
      ((Over.forget B).map ((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p)))).appLE (((Over.forget B).map (snd G (Over.mk p))) ⁻¹ᵁ U j ⊓ ((Over.forget B).map (ModObj.smul (M := G) (X := Over.mk p))) ⁻¹ᵁ U k) W hWb (c j k) *
        ((Over.forget B).map ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p)))).appLE (((Over.forget B).map (snd G (Over.mk p))) ⁻¹ᵁ U i ⊓ ((Over.forget B).map (ModObj.smul (M := G) (X := Over.mk p))) ⁻¹ᵁ U j) W hWr (c i j) := by
  -- Keep the maps as the let-bound names of the cocycle field and fix the middle object to the
  -- tensor form `G ⊗ X`, so that neither the elaborator nor the kernel unfolds the monoidal
  -- structure of `Over B` (the action map's source is `G ⊙ X` in the field).
  have h := lin.cocycle
  extract_lets a' q' m' b' r' hma hbq hmq at h
  have h2 := pullbackComparison_transition_cocycle (I := I) (Y := (Over.forget B).obj (Over.mk p))
    (X₁ := (Over.forget B).obj (G ⊗ Over.mk p)) (X₂ := (Over.forget B).obj ((G ⊗ G) ⊗ Over.mk p))
    a' q' m' b' r' hma hbq hmq E lin.pullbackIso.hom h
  exact h2 U s hcancel c hc i j k hWm hWb hWr

/-- The cocycle law of the linearization, evaluated in frames, as an identity of pulled-back units (step of analytic_line_linearization_nonempty) -/
theorem analyticLineCocycle {Y : Scheme} (f : Y ⟶ S) [algebraicAction : ModObj T (Over.mk f)]
    (L : InvertibleSheaf Y)
    (linearization :
      @CoherentLinearizationGeneral S T inferInstance Y f algebraicAction L.obj)
    (c : ∀ i j : (analyticLineFrames L).I, Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)ˣ)
    (hc :    ∀ i j : (analyticLineFrames L).I, 
      linearization.pullbackIso.hom.app ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
          ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_right
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j))) =
        ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j))) •
          (analyticLineQ f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_left
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) ) :
     ∀ (i j k : (analyticLineFrames L).I) {W : ((T ⊗ T) ⊗ (Over.mk f)).left.Opens}
        (hWm : W ≤ (analyticLineM f) ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k))
        (hWb : W ≤ (analyticLineB f) ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X j ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k))
        (hWr : W ≤ (analyticLineR f) ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)),
        (analyticLineM f).appLE ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k) W hWm
            ((c i k : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k))) =
          (analyticLineB f).appLE ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X j ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k) W hWb
              ((c j k : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X j ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k))) *
            (analyticLineR f).appLE ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) W hWr
              ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j))) 
    := by
  intro i j k W hWm hWb hWr
  exact linearizationTransitionCocycle linearization (analyticLineFrames L).X
    (fun i => Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))
    (fun i {_} hW _ _ h => analyticLineCancel L _
      ((analyticLineFrames L).iso i) hW h)
    (fun i j => (c i j : Γ((T ⊗ (Over.mk f)).left,
      (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)))
    hc i j k hWm hWb hWr

end HodgeAtoms
