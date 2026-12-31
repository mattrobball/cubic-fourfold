module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import StacksFrontier.CategoryTheory.Sites.Point.ModuleStalkDerived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullbackPreservesFiniteLocalGenerators
import Mathlib.CategoryTheory.Sites.Point.Comap
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkPullbackAtAPoint
import Mathlib.LinearAlgebra.TensorProduct.Pi

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u w

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- A point `q` of the total small etale site of `U'` has an image point `p` under a map
`a : U' ⟶ U`; it inherits every upper bound on the levels supporting the fibre of q,
lies over the images of the geometric points below `q`, and the stalk at `q` of a
pulled back module is free of rank `r` when the stalk of the module at `p` is. -/
theorem exists_point_map_modulePullback_free
    {U' U : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : U' ⟶ U)
    (q : (SimplicialSpaceEtaleSite.topology U').Point) :
    ∃ p : (SimplicialSpaceEtaleSite.topology U).Point,
      (∀ (n : SemiSimplexCategoryᵒᵖ) (K : Type u) [Field K]
        (ξ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)) ⟶ U'.obj n),
        IsTotalSitePointOver q n ξ → IsTotalSitePointOver p n (ξ ≫ a.app n)) ∧
      (∀ b : ℕ, (∀ X : SimplicialSpaceEtaleSite U', Nonempty (q.fiber.obj X) →
          X.obj.right.unop.len ≤ b) →
        ∀ X : SimplicialSpaceEtaleSite U, Nonempty (p.fiber.obj X) → X.obj.right.unop.len ≤ b) ∧
      ∀ (N : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))
        (r : ℕ),
        Nonempty ((Stacks.sheafModuleFiberOfCommRing p
            (SimplicialSpaceEtaleSite.structureSheaf U)).obj N ≅
          ModuleCat.of _ (ULift.{u + 1} (Fin r) →
            (p.presheafFiber (A := CommRingCat.{u + 1})).obj
              (SimplicialSpaceEtaleSite.structureSheaf U).obj)) →
        Nonempty ((Stacks.sheafModuleFiberOfCommRing q
            (SimplicialSpaceEtaleSite.structureSheaf U')).obj
              ((Sheaf.modulePullback _ _ (Ringed a)).obj N) ≅
          ModuleCat.of _ (ULift.{u + 1} (Fin r) →
            (q.presheafFiber (A := CommRingCat.{u + 1})).obj
              (SimplicialSpaceEtaleSite.structureSheaf U').obj)) := by
  let F := SimplicialSpaceEtaleSite.pullbackFunctor a
  let J := SimplicialSpaceEtaleSite.topology U
  let K := SimplicialSpaceEtaleSite.topology U'
  let R := SimplicialSpaceEtaleSite.structureSheaf U
  let S := SimplicialSpaceEtaleSite.structureSheaf U'
  let φ := SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
  have hsm := SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a
  have hcont : F.IsContinuous J K := hsm.1
  have hflat : RepresentablyFlat F := hsm.2
  have hcov : CoverPreserving J K F := CoverPreserving.of_isContinuous F J K
  have hsmall : InitiallySmall.{u + 1} ((F ⋙ q.fiber).Elements) :=
    initiallySmall_of_essentiallySmall (J := ((F ⋙ q.fiber).Elements))
  let p : J.Point.{u + 1} := q.comap F hcov
  refine ⟨p, ?_, ?_, ?_⟩
  · intro n K' hK ξ hξ
    refine ⟨fun O h hh l hl => ?_⟩
    let Oobj : SimplicialSpaceEtaleSite U := ⟨{ left := O, right := n, hom := h }, hh⟩
    let P : SimplicialSpaceEtaleSite U' := F.obj Oobj
    let l' : AlgSpace.ofScheme.obj (Spec (CommRingCat.of K')) ⟶ P.obj.left :=
      ObjectProperty.homMk (pullback.lift ξ.hom l.hom (by
        exact congrArg (fun g : AlgSpace.ofScheme.obj (Spec (CommRingCat.of K')) ⟶ U.obj n =>
          g.hom) hl.symm))
    have hl' : l' ≫ P.obj.hom = ξ := by
      apply ObjectProperty.hom_ext
      change l'.hom ≫ P.obj.hom.hom = ξ.hom
      exact pullback.lift_fst ξ.hom l.hom _
    have hqP := hξ.nonempty_fiber P.obj.left P.obj.hom P.property l' hl'
    change Nonempty (q.fiber.obj P)
    exact hqP
  · exact fun _ h X hx => h (F.obj X) hx
  · intro N r hN
    obtain ⟨f, hInv, _hSharp, _hIsoSharp, hPB⟩ :=
      HodgeAtoms.Stack.modulePullback_iso_stacksPullback R S φ
    obtain ⟨ePB⟩ := hPB
    have e0 := CategoryTheory.GrothendieckTopology.Point.sheafFiberComapIso
      (A := Type (u + 1)) (Φ := q) F hcov
    let e1 : Functor.sheafPullback F (Type (u + 1)) J K ≅ φ.geometric.L :=
      Functor.sheafPullbackConstruction.sheafPullbackIso F (Type (u + 1)) J K
    let e : p.sheafFiber (A := Type (u + 1)) ≅
        f.toToposHom.inverseImage ⋙ q.sheafFiber (A := Type (u + 1)) :=
      e0 ≪≫ Functor.isoWhiskerRight e1 q.sheafFiber ≪≫
        Functor.isoWhiskerRight (eqToIso hInv.symm) q.sheafFiber
    have hstalk := Stacks.Sheaves.StalkPullback.stalkFunctorIso f q p e
    obtain ⟨hN⟩ := hN
    let ψ := Stacks.Sheaves.StalkPullback.stalkRingMap f q p e
    let ePBq := (Stacks.sheafModuleFiberOfCommRing q S).mapIso (ePB.app N)
    let eStalk := hstalk.app N
    let eFree : (ModuleCat.extendScalars ψ).obj
          (ModuleCat.of (Stacks.ringFiber p R.obj)
            (ULift.{u + 1} (Fin r) → Stacks.ringFiber p R.obj)) ≅
        ModuleCat.of (Stacks.ringFiber q S.obj)
          (ULift.{u + 1} (Fin r) → Stacks.ringFiber q S.obj) := by
      let _ : Algebra (Stacks.ringFiber p R.obj) (Stacks.ringFiber q S.obj) := ψ.toAlgebra
      exact (TensorProduct.piScalarRight (Stacks.ringFiber p R.obj)
        (Stacks.ringFiber q S.obj) (Stacks.ringFiber q S.obj)
        (ULift.{u + 1} (Fin r))).toModuleIso
    exact ⟨ePBq ≪≫ eStalk ≪≫ (ModuleCat.extendScalars ψ).mapIso hN ≪≫ eFree⟩

end HodgeAtoms.Stack
