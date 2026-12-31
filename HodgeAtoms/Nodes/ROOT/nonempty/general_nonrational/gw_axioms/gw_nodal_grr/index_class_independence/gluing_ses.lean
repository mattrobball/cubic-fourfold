module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.push_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.section_push
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.split_sequence

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite
open MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.catToReflQuiver
attribute [-instance] Stacks.CategoryTheory.Abelian.abelianRegular
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback
attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

universe u

/-- For a finite locally free globally generated module `E` on `Y` and a nodal gluing short exact
sequence on the glued curve `C`, the pushforward along `π` of the glued sequence (after tensoring
with `f^*E` and the projection formula) gives a short exact sequence
`0 → P E → P' 0 E ⊞ P' 1 E → ev E → 0` on `M`. -/
theorem gluing_shortExact
    {C M : StackOver ℂₛ} {Y : Over ℂₛ}
    (π : StackOver.Hom C M) (f : StackInGroupoids.Hom C.X (schemeStack Y.left))
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hProper : IsProperStack π.left)
    (hFlatFP : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) π.left)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    (C' : Fin 2 → StackOver ℂₛ) (π' : ∀ l, StackOver.Hom (C' l) M)
    (hC' : ∀ l, IsDeligneMumford (C' l).X)
    (ν : ∀ l, StackInGroupoids.Hom (C' l).X C.X)
    (a : ∀ l, Cell((C' l).X,M.X;(ν l).vcomp π.left,(π' l).left))
    (σ : StackInGroupoids.Hom M.X C.X)
    (cellσ : Cell(M.X,M.X;σ.vcomp π.left,Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor))
    (T : ShortComplex (ModEt[C.X])) (hT : T.ShortExact)
    (i1 : T.X₁ ≅ 𝟙_ (ModEt[C.X]))
    (i2 : T.X₂ ≅
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (ν 0) hC (hC' 0))).obj
          (𝟙_ (ModEt[(C' 0).X])) ⊞
        (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (ν 1) hC (hC' 1))).obj
          (𝟙_ (ModEt[(C' 1).X])))
    (i3 : T.X₃ ≅
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism σ hC hM)).obj
        (𝟙_ (ModEt[M.X])))
    (E : ModEt[schemeStack Y.left])
    (hE : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) E)
    (gen : E.GeneratingSections) (hgen : gen.IsFiniteType) :
    let hY := schemeStack_isDeligneMumford Y.left
    let push {X X' : StackInGroupoids.{0}} (g : StackInGroupoids.Hom X' X)
        (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') : ModEt[X'] ⥤ ModEt[X] :=
      Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')
    let pull {X X' : StackInGroupoids.{0}} (g : StackInGroupoids.Hom X' X)
        (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') : ModEt[X] ⥤ ModEt[X'] :=
      Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')
    let P (E : ModEt[schemeStack Y.left]) : ModEt[M.X] :=
      (push π.left hM hC).obj ((pull f hY hC).obj E)
    let P' (l : Fin 2) (E : ModEt[schemeStack Y.left]) : ModEt[M.X] :=
      (push (π' l).left hM (hC' l)).obj ((pull ((ν l).vcomp f) hY (hC' l)).obj E)
    let Ev (E : ModEt[schemeStack Y.left]) : ModEt[M.X] :=
      (pull (σ.vcomp f) hY hM).obj E
    ∃ (u : P E ⟶ P' 0 E ⊞ P' 1 E) (v : P' 0 E ⊞ P' 1 E ⟶ Ev E) (w : u ≫ v = 0),
      (ShortComplex.mk u v w).ShortExact := by
  intro hY push pull P P' Ev
  let N : ModEt[C.X] := (pull f hY hC).obj E
  have hN : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) N :=
    isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree
      (RingEt[schemeStack Y.left]) (RingEt[C.X])
      (inducedEtaleRingedToposMorphism f hY hC) hE
  obtain ⟨N', ⟨p1⟩, ⟨p2⟩⟩ := exists_exactPairings N hN
  letI : ExactPairing N' N := p1
  letI : ExactPairing N N' := p2
  let S₀ : ShortComplex (ModEt[C.X]) := T.map (MonoidalCategory.tensorRight N)
  have hS₀ : S₀.ShortExact :=
    tensorRight_shortExact (E := N) (E' := N') hT
  let j1 : S₀.X₁ ≅ N :=
    (MonoidalCategory.tensorRight N).mapIso i1 ≪≫ λ_ N
  obtain ⟨u, v, w, hSpush⟩ :=
    pushforward_shortExact_of_finiteLocallyFree_firstTerm π f hC hM hProper hFlatFP hFibre
      E hE gen hgen S₀ hS₀ j1
  let pushπ : ModEt[C.X] ⥤ ModEt[M.X] := push π.left hM hC
  have hPullPi : (Sheaf.modulePullback (RingEt[M.X]) (RingEt[C.X])
      (inducedEtaleRingedToposMorphism π.left hM hC)).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (RingEt[M.X]) (RingEt[C.X])
      (inducedEtaleRingedToposMorphism π.left hM hC)).choose
  haveI := hPullPi
  have hPushAdd : pushπ.Additive :=
    (Sheaf.modulePullbackDirectImageAdjunction (RingEt[M.X]) (RingEt[C.X])
      (inducedEtaleRingedToposMorphism π.left hM hC)).right_adjoint_additive
  haveI : pushπ.Additive := hPushAdd
  haveI : (MonoidalCategory.tensorRight N).Additive := inferInstance
  let k1 : P E ≅ pushπ.obj S₀.X₁ := pushπ.mapIso j1.symm
  have hPushNuIso (l : Fin 2) :
      pushπ.obj ((push (ν l) hC (hC' l)).obj (𝟙_ (ModEt[(C' l).X])) ⊗ N) ≅ P' l E := by
    let j := Classical.choice (projection_unit (ν l) hC (hC' l) N hN)
    let eta := Classical.choice (nonempty_push_comp_push_eq_push π (π' l) (ν l) hC hM (hC' l) (a l))
    let comp := HodgeAtoms.etaleModuleCompIso f (ν l) hY hC (hC' l)
    let e₂ : pushπ.obj ((push (ν l) hC (hC' l)).obj ((pull (ν l) hC (hC' l)).obj N)) ≅ P' l E :=
      eta.app ((pull (ν l) hC (hC' l)).obj N) ≪≫
        (push (π' l).left hM (hC' l)).mapIso ((comp.app E).symm)
    exact pushπ.mapIso j ≪≫ e₂
  let k2rev : pushπ.obj S₀.X₂ ≅ P' 0 E ⊞ P' 1 E :=
    pushπ.mapIso ((MonoidalCategory.tensorRight N).mapIso i2) ≪≫
      pushπ.mapIso (CategoryTheory.Functor.mapBiprodNegIso (MonoidalCategory.tensorRight N) _ _) ≪≫
      (CategoryTheory.Functor.mapBiprodNegIso pushπ _ _) ≪≫
      biprod.mapIso (hPushNuIso 0) (hPushNuIso 1)
  let k2 : P' 0 E ⊞ P' 1 E ≅ pushπ.obj S₀.X₂ := k2rev.symm
  let k3rev : pushπ.obj S₀.X₃ ≅ Ev E := by
    let jσ := Classical.choice (projection_unit σ hC hM N hN)
    let etaσ := Classical.choice (nonempty_push_comp_eq_id π σ hC hM cellσ)
    exact pushπ.mapIso ((MonoidalCategory.tensorRight N).mapIso i3) ≪≫
      pushπ.mapIso jσ ≪≫
      etaσ.app ((pull σ hC hM).obj N) ≪≫
      (HodgeAtoms.etaleModuleCompIso f σ hY hC hM).symm.app E
  let k3 : Ev E ≅ pushπ.obj S₀.X₃ := k3rev.symm
  exact HodgeAtoms.exists_shortExact_of_iso hSpush k1 k2 k3

end HodgeAtoms.Stack
