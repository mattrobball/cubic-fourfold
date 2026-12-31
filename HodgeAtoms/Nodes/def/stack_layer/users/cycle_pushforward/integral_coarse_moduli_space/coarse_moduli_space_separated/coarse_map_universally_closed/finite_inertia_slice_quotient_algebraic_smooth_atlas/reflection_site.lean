module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothMorphismProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.EnlargementAboveCardinal

/-!
# A representing algebraic space on a sufficiently large big fppf site

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection`: for a test scheme
`T` and a point `t` of `W0` over `T`, choose a big fppf site `B` containing `B0`, the terminal
scheme, `Ua` and `T`, restrict the point to `B`, and apply the hypothesis that the restricted
presentation is representable by algebraic spaces, smooth and surjective. This gives an
algebraic space `G` over `T` on `B` representing the restricted 2-fibre product, whose
structural morphism to `T` is smooth and surjective as a morphism of algebraic spaces over the
terminal scheme.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- For a test point `t𝒳` over `T`, some big fppf site containing `B0`, the terminal scheme,
`Ua` and `T` carries a representing algebraic space for the restricted presentation, smooth
and surjective over `T`. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_site"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_site
    (W0 : StackInGroupoids.{u}) (Ua : Scheme.{u})
    (p : (schemeStack Ua).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (𝒳 : StackOver (⊤_ Scheme.{u})) (h𝒳 : 𝒳.X = W0)
    (pOver : StackOver.Hom (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (hlink : HEq pOver.left p) (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hpres : ∀ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u})) (hUa : B.Contains Ua)
      (hB0B : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B0 B),
        ∃ (hrep : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces
            B (⊤_ Scheme.{u}) hSB
            (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver).hom),
          Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
              B (⊤_ Scheme.{u}) hSB
              (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B (⊤_ Scheme.{u}) hSB)
              (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)
              hrep ∧
          Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
              B (⊤_ Scheme.{u}) hSB
              (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B (⊤_ Scheme.{u}) hSB)
              (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)
              hrep)
    (T : Scheme.{u})
    (t𝒳 : (schemeStack T).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (ht𝒳 : ∀ (S : Scheme.{u}) (h : S ⟶ T),
      𝒳.str ((t𝒳.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨h⟩⟩)) =
        h ≫ Limits.terminal.from T) :
    ∃ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u})) (hUa : B.Contains Ua)
      (hB0B : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B0 B) (hT : B.Contains T)
      (y : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T))) ⥤
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.obj)
      (hy : y ⋙ (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p =
        Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
      (hylink : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).obj
          (y.obj W) =
        (StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
          (Limits.terminal.from T) t𝒳 ht𝒳).obj W)
      (G : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ ⥤ Type u)
      (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T hT G),
      Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
            (Limits.terminal.from T)).hom)
          (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p
          y
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)))
        (Stacks.CategoryTheory.presheafOfCategories (G ⋙ typeToCat)).p) ∧
      Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B (⊤_ Scheme.{u}) hSB
        (Stacks.AlgebraicGeometry.algebraicSpaceMap B (⊤_ Scheme.{u}) hSB
          (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T))
          ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T (⊤_ Scheme.{u}) hT hSB
            (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom).obj ⟨G, hG⟩)) ∧
      Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B (⊤_ Scheme.{u}) hSB
        (Stacks.AlgebraicGeometry.algebraicSpaceMap B (⊤_ Scheme.{u}) hSB
          (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T))
          ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T (⊤_ Scheme.{u}) hT hSB
            (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom).obj ⟨G, hG⟩)) := by
  obtain ⟨B, hB0B, hcut⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_isContained_lt_cutoff B0
    (max (Stacks.AlgebraicGeometry.Scheme.size (⊤_ Scheme.{u})) (max (Stacks.AlgebraicGeometry.Scheme.size Ua) (Stacks.AlgebraicGeometry.Scheme.size T)))
  have hSB : B.Contains (⊤_ Scheme.{u}) := (le_max_left _ _).trans_lt hcut
  have hUa : B.Contains Ua :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hcut
  have hT : B.Contains T :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hcut
  obtain ⟨hrep, hsurj, hsm⟩ := hpres B hSB hUa hB0B
  let y₀ := StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
    (Limits.terminal.from T) t𝒳 ht𝒳
  let F := StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳
  have hFobj : ∀ a : StacksBridge.ToBigFppfObj B (⊤_ Scheme.{u}) hSB 𝒳,
      F.obj (StacksBridge.toCatFiberedInGroupoidsObj B (⊤_ Scheme.{u}) hSB a) = a :=
    fun a => StacksBridge.toCatFiberedInGroupoidsToObj_obj B (⊤_ Scheme.{u}) hSB a
  let ymap : ∀ {W W' : Over (Over.left
        (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)))},
      (W ⟶ W') → (StacksBridge.toCatFiberedInGroupoidsObj B (⊤_ Scheme.{u}) hSB (y₀.obj W) ⟶
        StacksBridge.toCatFiberedInGroupoidsObj B (⊤_ Scheme.{u}) hSB (y₀.obj W')) :=
    fun {W W'} g => F.preimage (eqToHom (hFobj (y₀.obj W)) ≫ y₀.map g ≫
      eqToHom (hFobj (y₀.obj W')).symm)
  have hymapF : ∀ {W W' : Over (Over.left
        (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)))} (g : W ⟶ W'),
      F.map (ymap g) = eqToHom (hFobj (y₀.obj W)) ≫ y₀.map g ≫
        eqToHom (hFobj (y₀.obj W')).symm :=
    fun {W W'} g => F.map_preimage _
  let y : Over (Over.left
        (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T))) ⥤
      (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.obj :=
    { obj := fun W => StacksBridge.toCatFiberedInGroupoidsObj B (⊤_ Scheme.{u}) hSB
        (y₀.obj W)
      map := fun {W W'} g => ymap g
      map_id := by
        intro W
        apply CategoryTheory.Functor.Faithful.map_injective (F := F)
        show F.map (ymap (𝟙 W)) = F.map (𝟙 _)
        rw [hymapF]
        simp only [CategoryTheory.Functor.map_id]
        simp
      map_comp := by
        intro W W' W'' g h
        apply CategoryTheory.Functor.Faithful.map_injective (F := F)
        show F.map (ymap (g ≫ h)) = F.map (ymap g ≫ ymap h)
        rw [hymapF]
        simp only [CategoryTheory.Functor.map_comp]
        rw [hymapF, hymapF]
        simp [Category.assoc] }
  have hyF : y ⋙ F = y₀ := by
    refine CategoryTheory.Functor.ext (fun W => hFobj (y₀.obj W)) (fun W W' g => ?_)
    exact hymapF g
  have hy : y ⋙ (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p =
      Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom := by
    rw [← StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B (⊤_ Scheme.{u}) hSB 𝒳,
      ← CategoryTheory.Functor.assoc]
    show (y ⋙ F) ⋙ StacksBridge.toBigFppfProj B (⊤_ Scheme.{u}) hSB 𝒳 = _
    rw [hyF]
    show (StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
        (Limits.terminal.from T) t𝒳 ht𝒳) ⋙
        StacksBridge.toBigFppfProj B (⊤_ Scheme.{u}) hSB 𝒳 = _
    rw [StacksBridge.mrPointFunctor_comp_proj]
    rfl
  have hylink : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).obj
      (y.obj W) =
      (StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
        (Limits.terminal.from T) t𝒳 ht𝒳).obj W :=
    fun W => hFobj (y₀.obj W)
  obtain ⟨G, hG, hequiv⟩ := hrep
    (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)) y hy
  have hsm' := hsm (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)) y hy G hG
    hequiv
  have hsurj' := hsurj (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)) y hy G hG
    hequiv
  exact ⟨B, hSB, hUa, hB0B, hT, y, hy, hylink, G, hG, hequiv, hsm', hsurj'⟩

end HodgeAtoms.Stack
