module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_character
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.pulled_index
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.etale_target_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public section
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pretriangulated MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.Stack

namespace HodgeAtoms
open HodgeAtoms.Stack

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

set_option cleanup.letToHave false


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback
set_option backward.isDefEq.respectTransparency false

/-- For a generated target bundle the glued direct image character is
the branch sum less the evaluation at the common point. -/
theorem qrrFlowGRRGeneratedBranch {C M : StackOver (Spec (.of ℂ))}
    {L R : StackInGroupoids.{0}}
    (π : StackOver.Hom C M) (hC : IsDeligneMumford C.X) (hQ : IsSeparatedDMFiniteType M)
    (data : StackAcyclicPushforwardData π hC hQ.1)
    (hL : IsDeligneMumford L) (hR : IsDeligneMumford R)
    (l : StackInGroupoids.Hom L C.X) (r : StackInGroupoids.Hom R C.X)
    (σ : StackInGroupoids.Hom M.X C.X)
    (πL : StackInGroupoids.Hom L M.X) (πR : StackInGroupoids.Hom R M.X)
    (el : Cell(L,M.X; πL,l.vcomp π.left)) (er : Cell(R,M.X; πR,r.vcomp π.left))
    (es : Cell(M.X,M.X; Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor,σ.vcomp π.left))
    {Y : SmoothProjectiveComplexVariety} (ev : StackInGroupoids.Hom C.X (schemeStack Y.scheme))
    (V : ModEt[schemeStack Y.scheme])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V)
    (gen : ∃ s : V.GeneratingSections, s.IsFiniteType)
    (G E H D : StackFiniteLocallyFreeModule M.X) (mG mE mH mD : ℕ)
    (hg : ∀ x t, (G.pullback x).rank t = mG) (he : ∀ x t, (E.pullback x).rank t = mE)
    (hh : ∀ x t, (H.pullback x).rank t = mH) (hd : ∀ x t, (D.pullback x).rank t = mD) :
    let A := inducedEtaleRingedToposMorphism l hC hL
    let B := inducedEtaleRingedToposMorphism r hC hR
    let Z := inducedEtaleRingedToposMorphism σ hC hQ.1
    let left := (Sheaf.moduleDirectImage A).obj (𝟙_ (ModEt[L]))
    let right := (Sheaf.moduleDirectImage B).obj (𝟙_ (ModEt[R]))
    let node := (Sheaf.moduleDirectImage Z).obj (𝟙_ (ModEt[M.X]))
    let hY := schemeStack_isDeligneMumford Y.scheme
    let N := (modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism ev hY hC)).obj V
    let NL := (modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism (l.vcomp ev) hY hL)).obj V
    let NR := (modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism (r.vcomp ev) hY hR)).obj V
    let NZ := (modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism (σ.vcomp ev) hY hQ.1)).obj V
    let PL := moduleDirectImage (inducedEtaleRingedToposMorphism πL hQ.1 hL)
    let PR := moduleDirectImage (inducedEtaleRingedToposMorphism πR hQ.1 hR)
    let P := moduleDirectImage (inducedEtaleRingedToposMorphism π.left hQ.1 hC)
    ∀ {a : 𝟙_ (ModEt[C.X]) ⟶ left} {b : 𝟙_ (ModEt[C.X]) ⟶ right}
      {f : left ⟶ node} {g : right ⟶ node} (_ : IsPullback a b f g) [Epi f],
      let F := SheafOfModules.restrictScalars.{1} (structureSheafComparison M.X).hom
      ∀ (_ : F.obj (stackFiniteLocallyFree_toEtale G) ≅ P.obj N)
        (_ : F.obj (stackFiniteLocallyFree_toEtale E) ≅ PL.obj NL)
        (_ : F.obj (stackFiniteLocallyFree_toEtale H) ≅ PR.obj NR)
        (_ : F.obj (stackFiniteLocallyFree_toEtale D) ≅ NZ) (k : ℕ) (m : ℤ),
      (dmStackChernCharacter M hQ).1 G mG hg k m =
        (dmStackChernCharacter M hQ).1 E mE he k m +
        (dmStackChernCharacter M hQ).1 H mH hh k m -
        (dmStackChernCharacter M hQ).1 D mD hd k m := by
  intro A B Z left right node hY N NL NR NZ PL PR P a b f g sq hf F eG eE eH eD k m
  have hn : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) N :=
    isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree _ _
      (inducedEtaleRingedToposMorphism ev hY hC) hV
  obtain ⟨s,hs⟩ := gen
  have hac : StackFibreAcyclic π hC hQ.1 N :=
    (stackFibreAcyclic_iff π hC hQ.1 N).mpr
      ((exists_generatingSections_modulePullback _ _
        (inducedEtaleRingedToposMorphism ev hY hC) s hs).elim
          (fibreAcyclic_of_generatingSections π hC N hn))
  exact qrrFlowGRRBranchCharacter π hC hQ.1 data hL hR l r σ πL πR el er es N hn hac hQ
    G E H D mG mE mH mD hg he hh hd sq eG
    (eE ≪≫ PL.mapIso ((etaleModuleCompIso ev l hY hC hL).app V))
    (eH ≪≫ PR.mapIso ((etaleModuleCompIso ev r hY hC hR).app V))
    (eD ≪≫ (etaleModuleCompIso ev σ hY hC hQ.1).app V) k m

/-- Normalize the stable-map index on a matching stack. Both branch
operators project to their own indices, and their sum minus the node
character projects to the original index. -/
theorem qrrFlowGRRIndexNormalization {C M : StackOver (Spec (.of ℂ))}
    {L R : StackInGroupoids.{0}}
    (π : StackOver.Hom C M) (hC : IsDeligneMumford C.X) (hQ : IsSeparatedDMFiniteType M)
    (data : StackAcyclicPushforwardData π hC hQ.1)
    (hL : IsDeligneMumford L) (hR : IsDeligneMumford R)
    (l : StackInGroupoids.Hom L C.X) (r : StackInGroupoids.Hom R C.X)
    (σ : StackInGroupoids.Hom M.X C.X)
    (πL : StackInGroupoids.Hom L M.X) (πR : StackInGroupoids.Hom R M.X)
    (el : Cell(L,M.X; πL,l.vcomp π.left)) (er : Cell(R,M.X; πR,r.vcomp π.left))
    (es : Cell(M.X,M.X; Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor,σ.vcomp π.left))
    {Y : SmoothProjectiveComplexVariety} (ev : StackInGroupoids.Hom C.X (schemeStack Y.scheme))
    {nG : ℕ} {βG : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (UG : StableMapUniversalCurve Y nG βG) (AG : NodalSchemeChart UG.proj)
    (etG : IsRepresentableWith (HoldsViaSome @Etale) AG.toBase)
    (surG : IsRepresentableWith (HoldsViaSome @Surjective) AG.toBase)
    (fG : StackOver.Hom M (stableMapDMRealization Y nG βG))
    (pfG : IsProperMorphismDMStacks hQ (stableMapDMRealization_dm Y nG βG) fG)
    {uG : StackInGroupoids.Hom C.X UG.curve}
    (sqG : TwoCartesianSquareAt (Y := C.X.toSchPseudofunctor) UG.proj fG.left uG π.left)
    (cG : Cell(C.X,schemeStack Y.scheme; uG.vcomp UG.f,ev))
    {nL : ℕ} {βL : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (UL : StableMapUniversalCurve Y nL βL) (AL : NodalSchemeChart UL.proj)
    (etL : IsRepresentableWith (HoldsViaSome @Etale) AL.toBase)
    (surL : IsRepresentableWith (HoldsViaSome @Surjective) AL.toBase)
    (fL : StackOver.Hom M (stableMapDMRealization Y nL βL))
    (pfL : IsProperMorphismDMStacks hQ (stableMapDMRealization_dm Y nL βL) fL)
    {uL : StackInGroupoids.Hom L UL.curve}
    (sqL : TwoCartesianSquareAt (Y := L.toSchPseudofunctor) UL.proj fL.left uL πL)
    (cL : Cell(L,schemeStack Y.scheme; uL.vcomp UL.f,l.vcomp ev))
    {nR : ℕ} {βR : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (UR : StableMapUniversalCurve Y nR βR) (AR : NodalSchemeChart UR.proj)
    (etR : IsRepresentableWith (HoldsViaSome @Etale) AR.toBase)
    (surR : IsRepresentableWith (HoldsViaSome @Surjective) AR.toBase)
    (fR : StackOver.Hom M (stableMapDMRealization Y nR βR))
    (pfR : IsProperMorphismDMStacks hQ (stableMapDMRealization_dm Y nR βR) fR)
    {uR : StackInGroupoids.Hom R UR.curve}
    (sqR : TwoCartesianSquareAt (Y := R.toSchPseudofunctor) UR.proj fR.left uR πR)
    (cR : Cell(R,schemeStack Y.scheme; uR.vcomp UR.f,r.vcomp ev))
    (V : ModEt[schemeStack Y.scheme])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V)
    (D : StackFiniteLocallyFreeModule (schemeStack Y.scheme)) (d : ℕ)
    (hd : ∀ x t, (D.pullback x).rank t = d)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale D) ≅ V) :
    let A := inducedEtaleRingedToposMorphism l hC hL
    let B := inducedEtaleRingedToposMorphism r hC hR
    let Z := inducedEtaleRingedToposMorphism σ hC hQ.1
    let left := (Sheaf.moduleDirectImage A).obj (𝟙_ (ModEt[L]))
    let right := (Sheaf.moduleDirectImage B).obj (𝟙_ (ModEt[R]))
    let node := (Sheaf.moduleDirectImage Z).obj (𝟙_ (ModEt[M.X]))
    ∀ {a : 𝟙_ (ModEt[C.X]) ⟶ left} {b : 𝟙_ (ModEt[C.X]) ⟶ right}
      {f : left ⟶ node} {g : right ⟶ node} (_ : IsPullback a b f g) [Epi f],
      ∃ IL IR : ∀ (k : ℕ) (m : ℤ), rationalChowGroup M.X m →ₗ[ℚ]
          rationalChowGroup M.X (m - (k : ℤ)),
      ∀ (k : ℕ) (m : ℤ) (x : rationalChowGroup M.X m),
        chowProperPushforward ℂ (m - (k : ℤ)) hQ (stableMapDMRealization_dm Y nL βL) fL pfL
          (IL k m x) =
          stableMapIndexChernCharacter nL βL V hV k m
            (chowProperPushforward ℂ m hQ (stableMapDMRealization_dm Y nL βL) fL pfL x) ∧
        chowProperPushforward ℂ (m - (k : ℤ)) hQ (stableMapDMRealization_dm Y nR βR) fR pfR
          (IR k m x) =
          stableMapIndexChernCharacter nR βR V hV k m
            (chowProperPushforward ℂ m hQ (stableMapDMRealization_dm Y nR βR) fR pfR x) ∧
        chowProperPushforward ℂ (m - (k : ℤ)) hQ (stableMapDMRealization_dm Y nG βG) fG pfG
          (IL k m x + IR k m x -
            (dmStackChernCharacter M hQ).1 (stackFiniteLocallyFree_pullback (σ.vcomp ev) D)
              d (stackFiniteLocallyFree_pullback_rank (σ.vcomp ev) D d hd) k m x) =
          stableMapIndexChernCharacter nG βG V hV k m
            (chowProperPushforward ℂ m hQ (stableMapDMRealization_dm Y nG βG) fG pfG x) := by
  intro A B Z left right node a b f g sq hf
  obtain ⟨X,W,i,p,w,hs,hX,hW,gX,gW⟩ := exists_etale_target_resolution Y V hV
  let S := ShortComplex.mk i p w
  obtain ⟨D₁,D₂,d₁,d₂,hd₁,hd₂,⟨ed₁⟩,⟨ed₂⟩,nodeEq⟩ :=
    qrrFlowGRRNodeModel S hs hV hX hW hQ (σ.vcomp ev) D d hd e
  obtain ⟨G₁,G₂,g₁,g₂,hg₁,hg₂,⟨eg₁⟩,⟨eg₂⟩,projG⟩ :=
    qrrFlowGRRPulledIndex S hs hV hX hW hQ gX gW UG AG etG surG fG pfG hC sqG ev cG
  obtain ⟨L₁,L₂,l₁,l₂,hl₁,hl₂,⟨el₁⟩,⟨el₂⟩,projL⟩ :=
    qrrFlowGRRPulledIndex S hs hV hX hW hQ gX gW UL AL etL surL fL pfL hL sqL (l.vcomp ev) cL
  obtain ⟨R₁,R₂,r₁,r₂,hr₁,hr₂,⟨er₁⟩,⟨er₂⟩,projR⟩ :=
    qrrFlowGRRPulledIndex S hs hV hX hW hQ gX gW UR AR etR surR fR pfR hR sqR (r.vcomp ev) cR
  let ch := (dmStackChernCharacter M hQ).1
  refine ⟨fun k m => ch L₁ l₁ hl₁ k m - ch L₂ l₂ hl₂ k m,
    fun k m => ch R₁ r₁ hr₁ k m - ch R₂ r₂ hr₂ k m, ?_⟩
  intro k m x
  refine ⟨projL k m x,projR k m x,?_⟩
  have eq₁ := qrrFlowGRRGeneratedBranch π hC hQ data hL hR l r σ πL πR el er es ev X hX gX
    G₁ L₁ R₁ D₁ g₁ l₁ r₁ d₁ hg₁ hl₁ hr₁ hd₁ sq eg₁ el₁ er₁ ed₁ k m
  have eq₂ := qrrFlowGRRGeneratedBranch π hC hQ data hL hR l r σ πL πR el er es ev W hW gW
    G₂ L₂ R₂ D₂ g₂ l₂ r₂ d₂ hg₂ hl₂ hr₂ hd₂ sq eg₂ el₂ er₂ ed₂ k m
  refine Eq.trans ?_ (projG k m x)
  apply congrArg
  dsimp only [ch]
  rw [eq₁,eq₂,← nodeEq k m]
  simp only [LinearMap.add_apply, LinearMap.sub_apply]
  abel

end HodgeAtoms
