module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
import HodgeAtoms.Nodes.«def».scheme_grr.operations.api
import HodgeAtoms.Nodes.«def».scheme_grr.family_gysin_cap
public import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.LciGysinMapComposition
public import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.LciGysinFlat
public import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.CompletedHomogeneousComposite
public import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.LocalizedChernCompositionCompleted
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.CanonicalDiagonalFlat
public import StacksFrontier.AlgebraicGeometry.Chow.BivariantComposition.Class
public import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.ChernCharacterVectorBundle
public import StacksFrontier.AlgebraicGeometry.Chow.BabyLocalizedChern.InfinityClassCommute
public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.GysinCommuting
public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.Commuting
public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.Restriction

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry Stacks.AlgebraicGeometry.RegularIdealSheaf
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- The LCI Gysin map of a regular closed immersion of codimension `r` is the completed
regular normal Gysin class. -/
theorem lciGysinMap_eq_toCompleted_regularNormalGysinClass (C : ChowSituation.{u})
    {Z X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Z] [IsLocallyNoetherian X]
    (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r)
    (hlci : IsLocalCompleteIntersectionMorphism i) (h : GysinMapExists i) :
    lciGysinMap C (i ≫ sX) sX rfl hlci h =
      (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).toCompleted C := by
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ sX)
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI := IsRegularClosedImmersionOfCodim.isFiniteLocallyFreeOfRank_conormalModule i hreg
  haveI : SheafOfModules.IsFiniteLocallyFreeOfRank
      (VirtualNormalBundle.ofIsRegularImmersion i
        (IsRegularClosedImmersionOfCodim.isRegularImmersion i hreg)).bundle r :=
    isFiniteLocallyFreeOfRank_dualSheaf' (conormalModule i) r
  rw [lciGysinMap_eq_completedVirtualNormalGysinClass C sX i
      (IsRegularClosedImmersionOfCodim.isRegularImmersion i hreg) hlci h,
    completedVirtualNormalGysinClass_eq_toCompleted C (i ≫ sX) sX i rfl _ r]
  rfl

/-- The LCI Gysin map of a flat morphism of constant relative dimension `m` is the completed
flat pullback class. -/
theorem lciGysinMap_eq_toCompleted_flatPullback (C : ChowSituation.{u})
    {X Y : Scheme.{u}} (sX : X ⟶ C.S) (sY : Y ⟶ C.S)
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [Flat f] (hf : f ≫ sY = sX)
    (hlci : IsLocalCompleteIntersectionMorphism f) (h : GysinMapExists f)
    (m : ℕ) (hm : RelativeDimension f m) :
    lciGysinMap C sX sY hf hlci h =
      (flatPullbackBivariantClassOfInvertible C sX sY f hf m hm).toCompleted C := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  rw [lciGysinMap_eq_completedFlatPullbackOfFlatLCI, completedFlatPullbackOfFlatLCI]
  exact completedFlatPullback_eq_toCompleted C sX sY f hf m hm
    (fun a => ⟨m, relativeDimension_resConnectedComponent f m hm a⟩)

/-- A transported (copied) bivariant class caps a class on its own target the way the original
class does, up to heterogeneous equality. -/
theorem BivariantClass.copy_capTarget_heq (C : ChowSituation.{u})
    {X Y : Scheme.{u}} (sX : X ⟶ C.S) (sY : Y ⟶ C.S)
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (hf : f ≫ sY = sX)
    {p p' : ℤ} (hpp' : p = p') (c : BivariantClass C (gysinSystemOfInvertible C) sX sY f hf p)
    (k : ℤ) (β : chowGroup C sY k) :
    (BivariantClass.copy C (gysinSystemOfInvertible C) sX sY rfl hf hf hpp' c).capTarget
        C (gysinSystemOfInvertible C) sX sY f hf p' k β ≍
      c.capTarget C (gysinSystemOfInvertible C) sX sY f hf p k β := by
  subst hpp'
  rfl

/-- The cap product of a composite bivariant class against a class on its own target is the
composite of the cap products, up to heterogeneous equality. -/
theorem capTarget_bivariantCompositeOfInvertible_heq (C : ChowSituation.{u})
    {X Y Z : Scheme.{u}} (sX : X ⟶ C.S) (sY : Y ⟶ C.S) (sZ : Z ⟶ C.S)
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY] [LocallyOfFiniteType sZ]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (g : Y ⟶ Z) [LocallyOfFiniteType g]
    (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    {p q : ℤ}
    (a : BivariantClass C (gysinSystemOfInvertible C) sX sY f hf p)
    (b : BivariantClass C (gysinSystemOfInvertible C) sY sZ g hg q)
    (k : ℤ) (β : chowGroup C sZ k) :
    (bivariantCompositeOfInvertible C sX sY sZ f g hf hg p q a b).capTarget
        C (gysinSystemOfInvertible C) sX sZ (f ≫ g) (comp_comp_structureMorphism_eq hf hg)
        (p + q) k β ≍
      a.capTarget C (gysinSystemOfInvertible C) sX sY f hf p (k - q)
        (b.capTarget C (gysinSystemOfInvertible C) sY sZ g hg q k β) := by
  have hmorph1 : (testBaseChangeIso f (𝟙 Y) (pullbackIdIso g).inv (pullback.fst g (𝟙 Z))
        (by rw [Category.comp_id, pullbackIdIso_inv_eq_fst])).hom ≫ (pullbackIdIso f).inv =
      pullback.fst f (pullback.fst g (𝟙 Z)) := by
    simp only [pullbackIdIso_inv_eq_fst, testBaseChangeIso_hom_fst]
  have hmorph2 : (pullbackRightPullbackFstIso g (𝟙 Z) f).hom ≫ (pullbackIdIso (f ≫ g)).inv =
      pullback.fst f (pullback.fst g (𝟙 Z)) := by
    rw [pullbackIdIso_inv_eq_fst, pullbackRightPullbackFstIso_hom_fst]
  have hcompcap : (bivariantCompositeOfInvertible C sX sY sZ f g hf hg p q a b).cap (𝟙 Z) k
        (chowGroupCongr C (Category.id_comp sZ).symm k β) =
      chowGroupDegreeEquiv C (pullback.fst (f ≫ g) (𝟙 Z) ≫ sX) (show k - q - p = k - (p + q) by ring)
        (chowPushforwardOfIso C (pullback.fst f (pullback.fst g (𝟙 Z)) ≫ sX)
          (pullback.fst (f ≫ g) (𝟙 Z) ≫ sX)
          (pullbackRightPullbackFstIso g (𝟙 Z) f).hom
          (pullbackRightPullbackFstIso_hom_comp_fst_comp sX f g (𝟙 Z)) (k - q - p)
          (a.cap (pullback.fst g (𝟙 Z)) (k - q)
            (b.cap (𝟙 Z) k (chowGroupCongr C (Category.id_comp sZ).symm k β)))) := by
    show (bivariantComposite C (gysinSystemOfInvertible C) sX sY sZ f g hf hg p q a b _ _).cap
        _ _ _ = _
    rw [bivariantComposite_cap]
    rfl
  have hright : a.cap (𝟙 Y) (k - q)
        (chowGroupCongr C (Category.id_comp sY).symm (k - q)
          (chowPushforwardOfIso C (pullback.fst g (𝟙 Z) ≫ sY) sY (pullbackIdIso g).inv
            (pullbackIdIso_inv_comp g sY) (k - q)
            (b.cap (𝟙 Z) k (chowGroupCongr C (Category.id_comp sZ).symm k β)))) =
      chowPushforwardOfIso C (pullback.fst f (pullback.fst g (𝟙 Z)) ≫ sX)
        (pullback.fst f (𝟙 Y) ≫ sX)
        (testBaseChangeIso f (𝟙 Y) (pullbackIdIso g).inv (pullback.fst g (𝟙 Z))
          (by rw [Category.comp_id, pullbackIdIso_inv_eq_fst])).hom
        (by rw [← Category.assoc, testBaseChangeIso_hom_fst]) (k - q - p)
        (a.cap (pullback.fst g (𝟙 Z)) (k - q)
          (b.cap (𝟙 Z) k (chowGroupCongr C (Category.id_comp sZ).symm k β))) := by
    have h := BivariantClass.cap_chowPushforwardOfIso_map C a (𝟙 Y)
      (pullbackIdIso g).inv (pullback.fst g (𝟙 Z))
      (by rw [Category.comp_id, pullbackIdIso_inv_eq_fst]) (k - q)
      (b.cap (𝟙 Z) k (chowGroupCongr C (Category.id_comp sZ).symm k β))
    rw [GysinAtInfinity.chowPushforwardOfIso_eq_chowPush]
    exact h
  rw [BivariantClass.capTarget, BivariantClass.capTarget, BivariantClass.capTarget,
    hcompcap, hright, chowGroupDegreeEquiv_chowPushforwardOfIso,
    chowPushforwardOfIso_comp_eq C _ _ _ _ _ _ hmorph2 _ _ _ _,
    chowPushforwardOfIso_comp_eq C _ _ _ _ _ _ hmorph1 _ _ _ _,
    ← chowGroupDegreeEquiv_chowPushforwardOfIso]
  exact chowGroupDegreeEquiv_heq C _ _ _
  all_goals rfl

/-- The composite of the regular normal Gysin class of a regular closed immersion `i` of
codimension `r` with the flat pullback class of a flat morphism `π` of relative dimension
`r + d` is the flat pullback class of the composite, of relative dimension `d`. -/
theorem copy_bivariantComposite_regular_flatPullback_eq (C : ChowSituation.{u})
    {X P T : Scheme.{u}} (sT : T ⟶ C.S) [LocallyOfFiniteType sT]
    (i : X ⟶ P) [IsClosedImmersion i] [LocallyOfFiniteType i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r)
    (hlci_i : IsLocalCompleteIntersectionMorphism i) (h_i : GysinMapExists i)
    (π : P ⟶ T) [LocallyOfFiniteType π] [Flat π] [Flat (i ≫ π)] (n : ℕ)
    (hπ : RelativeDimension π n)
    (hlci_π : IsLocalCompleteIntersectionMorphism π) (h_π : GysinMapExists π)
    (d : ℕ) (hd : RelativeDimension (i ≫ π) d) (hn : (r : ℤ) + -(n : ℤ) = -(d : ℤ))
    (hlci_comp : IsLocalCompleteIntersectionMorphism (i ≫ π)) (h_comp : GysinMapExists (i ≫ π)) :
    BivariantClass.copy C (gysinSystemOfInvertible C) (i ≫ π ≫ sT) sT rfl
        (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl)
        (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl) hn
        (bivariantCompositeOfInvertible C (i ≫ π ≫ sT) (π ≫ sT) sT i π
          (Category.assoc i π sT).symm rfl (r : ℤ) (-(n : ℤ))
          (regularNormalGysinClass C (i ≫ π ≫ sT) (π ≫ sT) i
            (Category.assoc i π sT).symm hreg)
          (flatPullbackBivariantClassOfInvertible C (π ≫ sT) sT π rfl n hπ)) =
      flatPullbackBivariantClassOfInvertible C (i ≫ π ≫ sT) sT (i ≫ π)
        (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl) d hd := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (i ≫ π ≫ sT)
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (π ≫ sT)
  haveI : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian sT
  obtain ⟨hF, hcomp⟩ := lciGysinMap_comp C (i ≫ π ≫ sT) (π ≫ sT) sT
    (Category.assoc i π sT).symm rfl hlci_i hlci_π h_comp h_π
  have heq : (flatPullbackBivariantClassOfInvertible C (i ≫ π ≫ sT) sT (i ≫ π)
        (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl) d hd).toCompleted C =
      (BivariantClass.copy C (gysinSystemOfInvertible C) (i ≫ π ≫ sT) sT rfl
        (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl)
        (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl) hn
        (bivariantCompositeOfInvertible C (i ≫ π ≫ sT) (π ≫ sT) sT i π
          (Category.assoc i π sT).symm rfl (r : ℤ) (-(n : ℤ))
          (regularNormalGysinClass C (i ≫ π ≫ sT) (π ≫ sT) i
            (Category.assoc i π sT).symm hreg)
          (flatPullbackBivariantClassOfInvertible C (π ≫ sT) sT π rfl n hπ))).toCompleted C := by
    rw [← lciGysinMap_eq_toCompleted_flatPullback C (i ≫ π ≫ sT) sT (i ≫ π)
        (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl) hlci_comp h_comp d hd,
      hcomp,
      lciGysinMap_eq_toCompleted_regularNormalGysinClass C (π ≫ sT) i hreg hlci_i hF,
      lciGysinMap_eq_toCompleted_flatPullback C (π ≫ sT) sT π rfl hlci_π h_π n hπ,
      completedBivariantCompositeOfInvertible_toCompleted C (i ≫ π ≫ sT) (π ≫ sT) sT i π
        (Category.assoc i π sT).symm rfl hn _ _]
  have hseq := congrFun (congrArg
    (completedBivariantSequenceOfInvertible C (i ≫ π ≫ sT) sT (i ≫ π)
      (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl)) heq) (-(d : ℤ))
  rw [completedBivariantSequenceOfInvertible_toCompleted_self,
    completedBivariantSequenceOfInvertible_toCompleted_self] at hseq
  exact hseq.symm

/-- Step (5): the regular Gysin map of a regular closed immersion `i` of codimension `r`
applied to the flat pullback along `π` (relative dimension `r + d`) is the flat pullback
along the composite `q = i ≫ π` (relative dimension `d`). -/
theorem regularGysin_flatPullback_comp (C : ChowSituation.{u})
    {X P T : Scheme.{u}} (sT : T ⟶ C.S) [LocallyOfFiniteType sT]
    (i : X ⟶ P) [IsClosedImmersion i] [LocallyOfFiniteType i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r)
    (π : P ⟶ T) [LocallyOfFiniteType π] [Flat π] [LocallyOfFiniteType (i ≫ π)]
    [Flat (i ≫ π)] (d : ℕ)
    (hdq : RelativeDimension (i ≫ π) d) (hπ : RelativeDimension π (r + d))
    (hlci_i : IsLocalCompleteIntersectionMorphism i) (h_i : GysinMapExists i)
    (hlci_π : IsLocalCompleteIntersectionMorphism π) (h_π : GysinMapExists π)
    (hlci_q : IsLocalCompleteIntersectionMorphism (i ≫ π))
    (h_q : GysinMapExists (i ≫ π))
    (β : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sT j) :
    regularGysin C (π ≫ sT) i hreg (flatPull C sT π (r + d) hπ β) =
      flatPull C sT (i ≫ π) d hdq β := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (i ≫ π ≫ sT)
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (π ≫ sT)
  haveI : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian sT
  have hn : (r : ℤ) + -(((r + d : ℕ)) : ℤ) = -(d : ℤ) := by push_cast; ring
  have hmap : (regularGysin C (π ≫ sT) i hreg).comp (flatPull C sT π (r + d) hπ) =
      flatPull C sT (i ≫ π) d hdq := by
    refine rationalChowHomology_linearMap_ext C sT fun n a α => ?_
    simp only [LinearMap.comp_apply]
    rw [flatPull_of_tmul C sT π (r + d) hπ, regularGysin_of_tmul]
    have hRHS := flatPull_of_tmul C sT (i ≫ π) d hdq n a α
    have hidx : n + (((r + d : ℕ)) : ℤ) - (r : ℤ) = n + (d : ℤ) := by push_cast; ring
    have hof : ∀ {i' j' : ℤ} (h : i' = j') (x : chowGroup C (i ≫ (π ≫ sT)) i'),
        DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (i ≫ (π ≫ sT)) j) i' (a ⊗ₜ[ℤ] x) =
          DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (i ≫ (π ≫ sT)) j) j'
            (a ⊗ₜ[ℤ] chowGroupDegreeEquiv C (i ≫ (π ≫ sT)) h x) := by
      intro i' j' h x
      subst h
      simp [chowGroupDegreeEquiv_self]
    rw [hof hidx]
    have hflatπ : (flatPullbackBivariantClassOfInvertible C (π ≫ sT) sT π rfl (r + d) hπ).capTarget
          C (gysinSystemOfInvertible C) (π ≫ sT) sT π rfl (-(((r + d : ℕ)) : ℤ)) n α ≍
        flatPullbackChowOfRelativeDimension C (π ≫ sT) sT π rfl (r + d) hπ n α :=
      flatPullbackBivariantClass_capTarget_heq C (gysinSystemOfInvertible C) (π ≫ sT) sT π rfl
        (r + d) hπ (flatPullbackDescends C)
        (flatPullbackBivariantClassOfInvertible C (π ≫ sT) sT π rfl (r + d) hπ)
        (isBivariantFlatPullback_flatPullbackBivariantClassOfInvertible C (π ≫ sT) sT π rfl
          (r + d) hπ) n α
    have step1 : (regularNormalGysinClass C (i ≫ (π ≫ sT)) (π ≫ sT) i rfl hreg).capTargetHom
          C (gysinSystemOfInvertible C) (i ≫ (π ≫ sT)) (π ≫ sT) i rfl (r : ℤ)
          (n + (((r + d : ℕ)) : ℤ))
          (flatPullbackChowOfRelativeDimension C (π ≫ sT) sT π rfl (r + d) hπ n α) ≍
        (regularNormalGysinClass C (i ≫ π ≫ sT) (π ≫ sT) i (Category.assoc i π sT).symm
            hreg).capTarget
          C (gysinSystemOfInvertible C) (i ≫ π ≫ sT) (π ≫ sT) i (Category.assoc i π sT).symm
          (r : ℤ) (n - -(((r + d : ℕ)) : ℤ))
          ((flatPullbackBivariantClassOfInvertible C (π ≫ sT) sT π rfl (r + d) hπ).capTarget
            C (gysinSystemOfInvertible C) (π ≫ sT) sT π rfl (-(((r + d : ℕ)) : ℤ)) n α) := by
      have h := BivariantClass.capTargetHom_heq_of_heq
        (regularNormalGysinClass C (i ≫ (π ≫ sT)) (π ≫ sT) i rfl hreg)
        (show n + (((r + d : ℕ)) : ℤ) = n - -(((r + d : ℕ)) : ℤ) by ring) hflatπ.symm
      simp only [BivariantClass.capTargetHom_apply] at h
      exact h
    have step2 : (regularNormalGysinClass C (i ≫ π ≫ sT) (π ≫ sT) i (Category.assoc i π sT).symm
            hreg).capTarget
          C (gysinSystemOfInvertible C) (i ≫ π ≫ sT) (π ≫ sT) i (Category.assoc i π sT).symm
          (r : ℤ) (n - -(((r + d : ℕ)) : ℤ))
          ((flatPullbackBivariantClassOfInvertible C (π ≫ sT) sT π rfl (r + d) hπ).capTarget
            C (gysinSystemOfInvertible C) (π ≫ sT) sT π rfl (-(((r + d : ℕ)) : ℤ)) n α) ≍
        (bivariantCompositeOfInvertible C (i ≫ π ≫ sT) (π ≫ sT) sT i π
            (Category.assoc i π sT).symm rfl (r : ℤ) (-(((r + d : ℕ)) : ℤ))
            (regularNormalGysinClass C (i ≫ π ≫ sT) (π ≫ sT) i (Category.assoc i π sT).symm hreg)
            (flatPullbackBivariantClassOfInvertible C (π ≫ sT) sT π rfl (r + d) hπ)).capTarget
          C (gysinSystemOfInvertible C) (i ≫ π ≫ sT) sT (i ≫ π)
          (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl)
          ((r : ℤ) + -(((r + d : ℕ)) : ℤ)) n α :=
      (capTarget_bivariantCompositeOfInvertible_heq C (i ≫ π ≫ sT) (π ≫ sT) sT i π
        (Category.assoc i π sT).symm rfl
        (regularNormalGysinClass C (i ≫ π ≫ sT) (π ≫ sT) i (Category.assoc i π sT).symm hreg)
        (flatPullbackBivariantClassOfInvertible C (π ≫ sT) sT π rfl (r + d) hπ) n α).symm
    have step3 : (bivariantCompositeOfInvertible C (i ≫ π ≫ sT) (π ≫ sT) sT i π
            (Category.assoc i π sT).symm rfl (r : ℤ) (-(((r + d : ℕ)) : ℤ))
            (regularNormalGysinClass C (i ≫ π ≫ sT) (π ≫ sT) i (Category.assoc i π sT).symm hreg)
            (flatPullbackBivariantClassOfInvertible C (π ≫ sT) sT π rfl (r + d) hπ)).capTarget
          C (gysinSystemOfInvertible C) (i ≫ π ≫ sT) sT (i ≫ π)
          (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl)
          ((r : ℤ) + -(((r + d : ℕ)) : ℤ)) n α ≍
        (BivariantClass.copy C (gysinSystemOfInvertible C) (i ≫ π ≫ sT) sT rfl
            (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl)
            (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl) hn
            (bivariantCompositeOfInvertible C (i ≫ π ≫ sT) (π ≫ sT) sT i π
              (Category.assoc i π sT).symm rfl (r : ℤ) (-(((r + d : ℕ)) : ℤ))
              (regularNormalGysinClass C (i ≫ π ≫ sT) (π ≫ sT) i (Category.assoc i π sT).symm hreg)
              (flatPullbackBivariantClassOfInvertible C (π ≫ sT) sT π rfl (r + d) hπ))).capTarget
          C (gysinSystemOfInvertible C) (i ≫ π ≫ sT) sT (i ≫ π)
          (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl) (-(d : ℤ)) n α :=
      (BivariantClass.copy_capTarget_heq C (i ≫ π ≫ sT) sT (i ≫ π)
        (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl) hn
        (bivariantCompositeOfInvertible C (i ≫ π ≫ sT) (π ≫ sT) sT i π
          (Category.assoc i π sT).symm rfl (r : ℤ) (-(((r + d : ℕ)) : ℤ))
          (regularNormalGysinClass C (i ≫ π ≫ sT) (π ≫ sT) i (Category.assoc i π sT).symm hreg)
          (flatPullbackBivariantClassOfInvertible C (π ≫ sT) sT π rfl (r + d) hπ)) n α).symm
    have step4 : (BivariantClass.copy C (gysinSystemOfInvertible C) (i ≫ π ≫ sT) sT rfl
            (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl)
            (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl) hn
            (bivariantCompositeOfInvertible C (i ≫ π ≫ sT) (π ≫ sT) sT i π
              (Category.assoc i π sT).symm rfl (r : ℤ) (-(((r + d : ℕ)) : ℤ))
              (regularNormalGysinClass C (i ≫ π ≫ sT) (π ≫ sT) i (Category.assoc i π sT).symm hreg)
              (flatPullbackBivariantClassOfInvertible C (π ≫ sT) sT π rfl (r + d) hπ))).capTarget
          C (gysinSystemOfInvertible C) (i ≫ π ≫ sT) sT (i ≫ π)
          (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl) (-(d : ℤ)) n α =
        (flatPullbackBivariantClassOfInvertible C (i ≫ π ≫ sT) sT (i ≫ π)
            (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl) d hdq).capTarget
          C (gysinSystemOfInvertible C) (i ≫ π ≫ sT) sT (i ≫ π)
          (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl) (-(d : ℤ)) n α := by
      rw [copy_bivariantComposite_regular_flatPullback_eq C sT i hreg hlci_i h_i π (r + d) hπ
        hlci_π h_π d hdq hn hlci_q h_q]
    have step5 : (flatPullbackBivariantClassOfInvertible C (i ≫ π ≫ sT) sT (i ≫ π)
            (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl) d hdq).capTarget
          C (gysinSystemOfInvertible C) (i ≫ π ≫ sT) sT (i ≫ π)
          (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl) (-(d : ℤ)) n α ≍
        flatPullbackChowOfRelativeDimension C ((i ≫ π) ≫ sT) sT (i ≫ π) rfl d hdq n α :=
      flatPullbackBivariantClass_capTarget_heq C (gysinSystemOfInvertible C) (i ≫ π ≫ sT) sT
        (i ≫ π) (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl) d hdq
        (flatPullbackDescends C)
        (flatPullbackBivariantClassOfInvertible C (i ≫ π ≫ sT) sT (i ≫ π)
          (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl) d hdq)
        (isBivariantFlatPullback_flatPullbackBivariantClassOfInvertible C (i ≫ π ≫ sT) sT (i ≫ π)
          (comp_comp_structureMorphism_eq (Category.assoc i π sT).symm rfl) d hdq) n α
    have hHEq : (regularNormalGysinClass C (i ≫ (π ≫ sT)) (π ≫ sT) i rfl hreg).capTargetHom
          C (gysinSystemOfInvertible C) (i ≫ (π ≫ sT)) (π ≫ sT) i rfl (r : ℤ)
          (n + (((r + d : ℕ)) : ℤ))
          (flatPullbackChowOfRelativeDimension C (π ≫ sT) sT π rfl (r + d) hπ n α) ≍
        flatPullbackChowOfRelativeDimension C ((i ≫ π) ≫ sT) sT (i ≫ π) rfl d hdq n α :=
      step1.trans (step2.trans (step3.trans (by rw [step4]; exact step5)))
    have heq : chowGroupDegreeEquiv C (i ≫ (π ≫ sT)) hidx
          ((regularNormalGysinClass C (i ≫ (π ≫ sT)) (π ≫ sT) i rfl hreg).capTargetHom
            C (gysinSystemOfInvertible C) (i ≫ (π ≫ sT)) (π ≫ sT) i rfl (r : ℤ)
            (n + (((r + d : ℕ)) : ℤ))
            (flatPullbackChowOfRelativeDimension C (π ≫ sT) sT π rfl (r + d) hπ n α)) =
        flatPullbackChowOfRelativeDimension C ((i ≫ π) ≫ sT) sT (i ≫ π) rfl d hdq n α :=
      eq_of_heq ((chowGroupDegreeEquiv_heq C (i ≫ (π ≫ sT)) hidx _).trans hHEq)
    rw [heq]
    exact hRHS.symm
  exact LinearMap.congr_fun hmap β

end HodgeAtoms.SchemeGRR
