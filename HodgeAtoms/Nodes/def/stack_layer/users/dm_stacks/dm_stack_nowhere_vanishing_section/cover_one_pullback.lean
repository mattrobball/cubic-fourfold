module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.open_cover_image
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.pullback_comparison_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The level-one charts of a Zariski one-hypercover cover the corresponding pullback chart in
the étale site after mapping along a lift of the open-subscheme diagram. -/
@[blueprint "HodgeAtoms.Stack.openRestriction_cover_one_pullback"]
theorem openRestriction_cover_one_pullback (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (G : U.Opens ⥤ AlgebraicSpaceEtaleObject Y)
    (e : G ⋙ ({ obj := fun V => V.V
                map := fun f => EtaleSiteHom.φ f
                map_id := fun V => rfl
                map_comp := fun f g => rfl } :
        AlgebraicSpaceEtaleObject Y ⥤ AlgSpace.{u}) ≅
      U.restrictFunctor ⋙ Over.forget U ⋙ AlgSpace.ofScheme)
    {X : U.Opens} (E : (Opens.grothendieckTopology U).OneHypercover X)
    (i₁ i₂ : E.I₀)
    [HasPullback ((E.toPreOneHypercover.map G).f i₁) ((E.toPreOneHypercover.map G).f i₂)] :
    (E.toPreOneHypercover.map G).sieve₁' i₁ i₂ ∈ etaleTopology Y
      (pullback ((E.toPreOneHypercover.map G).f i₁) ((E.toPreOneHypercover.map G).f i₂)) := by
  letI := etaleSite_hasPullbacks Y
  let P := pullback (E.f i₁) (E.f i₂)
  have hbase :
      Sieve.ofArrows (fun j : E.I₁ i₁ i₂ => E.Y j)
        (fun j => E.toPreOneHypercover.toPullback j) ∈
          Opens.grothendieckTopology U P := by
    simpa only [PreOneHypercover.sieve₁'] using E.mem_sieve₁' i₁ i₂
  have hcover := openRestriction_map_open_cover Y U G e
    (fun j : E.I₁ i₁ i₂ => E.Y j)
    (fun j => E.toPreOneHypercover.toPullback j) hbase
  have hcomm :
      G.map (pullback.fst (E.f i₁) (E.f i₂)) ≫ G.map (E.f i₁) =
        G.map (pullback.snd (E.f i₁) (E.f i₂)) ≫ G.map (E.f i₂) := by
    simpa only [← Functor.map_comp] using
      congrArg G.map (pullback.condition :
        pullback.fst (E.f i₁) (E.f i₂) ≫ E.f i₁ =
          pullback.snd (E.f i₁) (E.f i₂) ≫ E.f i₂)
  let q : G.obj P ⟶
      pullback ((E.toPreOneHypercover.map G).f i₁) ((E.toPreOneHypercover.map G).f i₂) :=
    pullback.lift
    (G.map (pullback.fst (E.f i₁) (E.f i₂)))
    (G.map (pullback.snd (E.f i₁) (E.f i₂))) hcomm
  have hq : IsIso q := by
    simpa [q, P, PreOneHypercover.map, PreZeroHypercover.map] using
      (openRestriction_pullback_comparison_iso Y U G e (E.f i₁) (E.f i₂) hcomm)
  let qinv : pullback ((E.toPreOneHypercover.map G).f i₁)
      ((E.toPreOneHypercover.map G).f i₂) ⟶ G.obj P := by
    letI : IsIso q := hq
    exact inv q
  have hq_hom : q ≫ qinv = 𝟙 _ := by
    letI : IsIso q := hq
    simpa [qinv] using (IsIso.hom_inv_id q)
  have hq_inv : qinv ≫ q = 𝟙 _ := by
    letI : IsIso q := hq
    simpa [qinv] using (IsIso.inv_hom_id q)
  have hqfst :
      q ≫ pullback.fst ((E.toPreOneHypercover.map G).f i₁)
          ((E.toPreOneHypercover.map G).f i₂) =
        G.map (pullback.fst (E.f i₁) (E.f i₂)) := by
    dsimp [q, PreOneHypercover.map, PreZeroHypercover.map]
    exact pullback.lift_fst
      (G.map (pullback.fst (E.f i₁) (E.f i₂)))
      (G.map (pullback.snd (E.f i₁) (E.f i₂))) hcomm
  have hqsnd :
      q ≫ pullback.snd ((E.toPreOneHypercover.map G).f i₁)
          ((E.toPreOneHypercover.map G).f i₂) =
        G.map (pullback.snd (E.f i₁) (E.f i₂)) := by
    dsimp [q, PreOneHypercover.map, PreZeroHypercover.map]
    exact pullback.lift_snd
      (G.map (pullback.fst (E.f i₁) (E.f i₂)))
      (G.map (pullback.snd (E.f i₁) (E.f i₂))) hcomm
  have hmaps (j : E.I₁ i₁ i₂) :
      (E.toPreOneHypercover.map G).toPullback j =
        G.map (E.toPreOneHypercover.toPullback j) ≫ q := by
    apply pullback.hom_ext
    · rw [(E.toPreOneHypercover.map G).toPullback_fst j,
        PreOneHypercover.map_p₁ E.toPreOneHypercover G i₁ i₂ j]
      have hfirst : G.map (E.toPreOneHypercover.p₁ j) =
          G.map (E.toPreOneHypercover.toPullback j) ≫
            G.map (pullback.fst (E.f i₁) (E.f i₂)) := by
        rw [← Functor.map_comp, E.toPreOneHypercover.toPullback_fst]
      have hsecond : G.map (E.toPreOneHypercover.toPullback j) ≫
          G.map (pullback.fst (E.f i₁) (E.f i₂)) =
            G.map (E.toPreOneHypercover.toPullback j) ≫ (q ≫ pullback.fst _ _) :=
        congrArg (fun f => G.map (E.toPreOneHypercover.toPullback j) ≫ f) hqfst.symm
      have hthird : G.map (E.toPreOneHypercover.toPullback j) ≫
          (q ≫ pullback.fst _ _) =
            (G.map (E.toPreOneHypercover.toPullback j) ≫ q) ≫ pullback.fst _ _ :=
        (Category.assoc _ _ _).symm
      exact hfirst.trans (hsecond.trans hthird)
    · rw [(E.toPreOneHypercover.map G).toPullback_snd j,
        PreOneHypercover.map_p₂ E.toPreOneHypercover G i₁ i₂ j]
      have hfirst : G.map (E.toPreOneHypercover.p₂ j) =
          G.map (E.toPreOneHypercover.toPullback j) ≫
            G.map (pullback.snd (E.f i₁) (E.f i₂)) := by
        rw [← Functor.map_comp, E.toPreOneHypercover.toPullback_snd]
      have hsecond : G.map (E.toPreOneHypercover.toPullback j) ≫
          G.map (pullback.snd (E.f i₁) (E.f i₂)) =
            G.map (E.toPreOneHypercover.toPullback j) ≫ (q ≫ pullback.snd _ _) :=
        congrArg (fun f => G.map (E.toPreOneHypercover.toPullback j) ≫ f) hqsnd.symm
      have hthird : G.map (E.toPreOneHypercover.toPullback j) ≫
          (q ≫ pullback.snd _ _) =
            (G.map (E.toPreOneHypercover.toPullback j) ≫ q) ≫ pullback.snd _ _ :=
        (Category.assoc _ _ _).symm
      exact hfirst.trans (hsecond.trans hthird)
  have hSieve :
      (E.toPreOneHypercover.map G).sieve₁' i₁ i₂ =
        (Sieve.ofArrows (fun j : E.I₁ i₁ i₂ => G.obj (E.Y j))
          (fun j => G.map (E.toPreOneHypercover.toPullback j))).pullback qinv := by
    ext Z f
    change Sieve.ofArrows (fun j : E.I₁ i₁ i₂ => G.obj (E.Y j))
        (fun j => (E.toPreOneHypercover.map G).toPullback j) f ↔
      Sieve.ofArrows (fun j : E.I₁ i₁ i₂ => G.obj (E.Y j))
        (fun j => G.map (E.toPreOneHypercover.toPullback j)) (f ≫ qinv)
    constructor
    · intro hf
      obtain ⟨j, g, hf⟩ :=
        (Sieve.mem_ofArrows_iff
          (fun j : E.I₁ i₁ i₂ => G.obj (E.Y j))
          (fun j => (E.toPreOneHypercover.map G).toPullback j) f).mp hf
      apply (Sieve.mem_ofArrows_iff
        (fun j : E.I₁ i₁ i₂ => G.obj (E.Y j))
        (fun j => G.map (E.toPreOneHypercover.toPullback j)) (f ≫ qinv)).mpr
      refine ⟨j, g, ?_⟩
      calc
        f ≫ qinv = (g ≫ (E.toPreOneHypercover.map G).toPullback j) ≫ qinv := by
          rw [hf]
        _ = g ≫ ((G.map (E.toPreOneHypercover.toPullback j) ≫ q) ≫ qinv) := by
          rw [hmaps j]
          exact Category.assoc _ _ _
        _ = g ≫ (G.map (E.toPreOneHypercover.toPullback j) ≫ (q ≫ qinv)) :=
          congrArg (fun k => g ≫ k) (Category.assoc _ _ _)
        _ = g ≫ G.map (E.toPreOneHypercover.toPullback j) := by
          rw [hq_hom, Category.comp_id]
    · intro hf
      obtain ⟨j, g, h⟩ :=
        (Sieve.mem_ofArrows_iff
          (fun j : E.I₁ i₁ i₂ => G.obj (E.Y j))
          (fun j => G.map (E.toPreOneHypercover.toPullback j)) (f ≫ qinv)).mp hf
      apply (Sieve.mem_ofArrows_iff
        (fun j : E.I₁ i₁ i₂ => G.obj (E.Y j))
        (fun j => (E.toPreOneHypercover.map G).toPullback j) f).mpr
      refine ⟨j, g, ?_⟩
      calc
        f = f ≫ 𝟙 _ := (Category.comp_id f).symm
        _ = f ≫ (qinv ≫ q) := congrArg (fun k => f ≫ k) hq_inv.symm
        _ = (f ≫ qinv) ≫ q := (Category.assoc _ _ _).symm
        _ = (g ≫ G.map (E.toPreOneHypercover.toPullback j)) ≫ q :=
          congrArg (fun k => k ≫ q) h
        _ = g ≫ (G.map (E.toPreOneHypercover.toPullback j) ≫ q) :=
          Category.assoc _ _ _
        _ = g ≫ (E.toPreOneHypercover.map G).toPullback j := by rw [← hmaps j]
  rw [hSieve]
  exact (etaleTopology Y).pullback_stable qinv hcover

end HodgeAtoms.Stack
