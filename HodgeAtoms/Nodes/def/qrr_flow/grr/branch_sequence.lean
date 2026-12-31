module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.acyclic_normalization
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.split_sequence

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
import Mathlib.CategoryTheory.Adjunction.Unique
public section
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pretriangulated MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.Stack

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback


local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The direct image of a branch contribution is the direct image by
the branch projection, even when the projection triangle is a 2-cell. -/
theorem qrrFlowGRRBranchPush {C M L : StackInGroupoids.{0}}
    (hC : IsDeligneMumford C) (hM : IsDeligneMumford M) (hL : IsDeligneMumford L)
    (π : StackInGroupoids.Hom C M) (l : StackInGroupoids.Hom L C)
    (p : StackInGroupoids.Hom L M) (e : Cell(L,M; p,l.vcomp π)) (N : ModEt[L]) :
    Nonempty ((moduleDirectImage (inducedEtaleRingedToposMorphism π hM hC)).obj
      ((moduleDirectImage (inducedEtaleRingedToposMorphism l hC hL)).obj N) ≅
      (moduleDirectImage (inducedEtaleRingedToposMorphism p hM hL)).obj N) := by
  let a := modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism π hM hC)
  let b := modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism l hC hL)
  let c := modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism p hM hL)
  let z := etaleModuleTwoIso e hM hL ≪≫ etaleModuleCompIso π l hM hC hL
  exact ⟨(((a.comp b).ofNatIsoLeft z.symm).rightAdjointUniq c).app N⟩

/-- A section up to 2-isomorphism contributes its value on the base. -/
theorem qrrFlowGRRSectionPush {C M : StackInGroupoids.{0}}
    (hC : IsDeligneMumford C) (hM : IsDeligneMumford M)
    (π : StackInGroupoids.Hom C M) (σ : StackInGroupoids.Hom M C)
    (e : Cell(M,M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor,σ.vcomp π)) (N : ModEt[M]) :
    Nonempty ((moduleDirectImage (inducedEtaleRingedToposMorphism π hM hC)).obj
      ((moduleDirectImage (inducedEtaleRingedToposMorphism σ hC hM)).obj N) ≅ N) := by
  let a := modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism π hM hC)
  let b := modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism σ hC hM)
  let z := (etaleModuleIdIso M hM).symm ≪≫ etaleModuleTwoIso e hM hM ≪≫
    etaleModuleCompIso π σ hM hC hM
  exact ⟨(((a.comp b).ofNatIsoLeft z.symm).rightAdjointUniq Adjunction.id).app N⟩

/-- The normalization exact sequence with the actual branch projections
and the node value as its last term. -/
theorem qrrFlowGRRBranchSequence {C M : StackOver (Spec (.of ℂ))}
    {L R : StackInGroupoids.{0}}
    (π : StackOver.Hom C M) (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (data : StackAcyclicPushforwardData π hC hM)
    (hL : IsDeligneMumford L) (hR : IsDeligneMumford R)
    (l : StackInGroupoids.Hom L C.X) (r : StackInGroupoids.Hom R C.X)
    (σ : StackInGroupoids.Hom M.X C.X)
    (πL : StackInGroupoids.Hom L M.X) (πR : StackInGroupoids.Hom R M.X)
    (el : Cell(L,M.X; πL,l.vcomp π.left)) (er : Cell(R,M.X; πR,r.vcomp π.left))
    (es : Cell(M.X,M.X; Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor,σ.vcomp π.left))
    (N : ModEt[C.X]) (hN : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) N)
    (hac : StackFibreAcyclic π hC hM N) :
    let A := inducedEtaleRingedToposMorphism l hC hL
    let B := inducedEtaleRingedToposMorphism r hC hR
    let Z := inducedEtaleRingedToposMorphism σ hC hM
    let left := (Sheaf.moduleDirectImage A).obj (𝟙_ (ModEt[L]))
    let right := (Sheaf.moduleDirectImage B).obj (𝟙_ (ModEt[R]))
    let node := (Sheaf.moduleDirectImage Z).obj (𝟙_ (ModEt[M.X]))
    let NL := (modulePullback (RingEt[C.X]) (RingEt[L]) A).obj N
    let NR := (modulePullback (RingEt[C.X]) (RingEt[R]) B).obj N
    let NZ := (modulePullback (RingEt[C.X]) (RingEt[M.X]) Z).obj N
    let PL := moduleDirectImage (inducedEtaleRingedToposMorphism πL hM hL)
    let PR := moduleDirectImage (inducedEtaleRingedToposMorphism πR hM hR)
    let P := moduleDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)
    ∀ {a : 𝟙_ (ModEt[C.X]) ⟶ left} {b : 𝟙_ (ModEt[C.X]) ⟶ right}
      {f : left ⟶ node} {g : right ⟶ node} (_ : IsPullback a b f g) [Epi f],
      ∃ (i : P.obj N ⟶ PL.obj NL ⊞ PR.obj NR)
        (p : PL.obj NL ⊞ PR.obj NR ⟶ NZ)
        (w : i ≫ p = 0), (ShortComplex.mk i p w).ShortExact := by
  intro A B Z left right node NL NR NZ PL PR P a b f g sq hf
  obtain ⟨i,p,w,hs⟩ := qrrFlowGRRAcyclicNormalization π hC hM data hL hR l r σ N hN hac sq
  obtain ⟨iL⟩ := qrrFlowGRRBranchPush hC hM hL π.left l πL el NL
  obtain ⟨iR⟩ := qrrFlowGRRBranchPush hC hM hR π.left r πR er NR
  obtain ⟨iZ⟩ := qrrFlowGRRSectionPush hC hM π.left σ es NZ
  exact exists_shortExact_of_iso hs (Iso.refl (P.obj N)) (biprod.mapIso iL.symm iR.symm) iZ.symm

end HodgeAtoms
