module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.index_normalization
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.pulled_index
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.etale_target_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.generated_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.generated_finite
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

/-- Resolve both branch indices on their original moduli spaces. After
pullback of the four bundles to the matching stack, their signed sum
minus the node character projects to the glued index. -/
theorem qrrFlowGRRNormalizedResolution {C M : StackOver (Spec (.of ℂ))}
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
    {uL : StackInGroupoids.Hom L UL.curve}
    (sqL : TwoCartesianSquareAt (Y := L.toSchPseudofunctor) UL.proj fL.left uL πL)
    (cL : Cell(L,schemeStack Y.scheme; uL.vcomp UL.f,l.vcomp ev))
    {nR : ℕ} {βR : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (UR : StableMapUniversalCurve Y nR βR) (AR : NodalSchemeChart UR.proj)
    (etR : IsRepresentableWith (HoldsViaSome @Etale) AR.toBase)
    (surR : IsRepresentableWith (HoldsViaSome @Surjective) AR.toBase)
    (fR : StackOver.Hom M (stableMapDMRealization Y nR βR))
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
      ∃ (P : StableMapIndexResolution UL (stableMapDMRealization_dm Y nL βL).1 V),
      ∃ (T : StableMapIndexResolution UR (stableMapDMRealization_dm Y nR βR).1 V),
      ∀ (k : ℕ) (m : ℤ) (x : rationalChowGroup M.X m),
        chowProperPushforward ℂ (m - (k : ℤ)) hQ (stableMapDMRealization_dm Y nG βG) fG pfG
          ((dmStackChernCharacter M hQ).1 (stackFiniteLocallyFree_pullback fL.left P.EA)
              P.rankA (stackFiniteLocallyFree_pullback_rank fL.left P.EA P.rankA P.rank_A) k m x -
            (dmStackChernCharacter M hQ).1 (stackFiniteLocallyFree_pullback fL.left P.EB)
              P.rankB (stackFiniteLocallyFree_pullback_rank fL.left P.EB P.rankB P.rank_B) k m x +
            (dmStackChernCharacter M hQ).1 (stackFiniteLocallyFree_pullback fR.left T.EA)
              T.rankA (stackFiniteLocallyFree_pullback_rank fR.left T.EA T.rankA T.rank_A) k m x -
            (dmStackChernCharacter M hQ).1 (stackFiniteLocallyFree_pullback fR.left T.EB)
              T.rankB (stackFiniteLocallyFree_pullback_rank fR.left T.EB T.rankB T.rank_B) k m x -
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
  have hLm := (stableMapDMRealization_dm Y nL βL).1
  obtain ⟨l₁,L₁,hl₁,⟨eL₁⟩⟩ := exists_pushPull_generated_representation UL hLm X hX gX
    (isFiniteLocallyFree_pushPull UL hLm X hX gX)
  obtain ⟨el₁⟩ := qrrFlowGRRGeneratedPull UL AL etL surL hQ.1 hL sqL (l.vcomp ev) cL
    X hX gX L₁ eL₁
  obtain ⟨l₂,L₂,hl₂,⟨eL₂⟩⟩ := exists_pushPull_generated_representation UL hLm W hW gW
    (isFiniteLocallyFree_pushPull UL hLm W hW gW)
  obtain ⟨el₂⟩ := qrrFlowGRRGeneratedPull UL AL etL surL hQ.1 hL sqL (l.vcomp ev) cL
    W hW gW L₂ eL₂
  let P : StableMapIndexResolution UL hLm V :=
    ⟨X,W,i,p,w,hs,hX,hW,gX,gW,L₁,L₂,⟨eL₁⟩,⟨eL₂⟩,l₁,l₂,hl₁,hl₂⟩
  have hRm := (stableMapDMRealization_dm Y nR βR).1
  obtain ⟨r₁,R₁,hr₁,⟨eR₁⟩⟩ := exists_pushPull_generated_representation UR hRm X hX gX
    (isFiniteLocallyFree_pushPull UR hRm X hX gX)
  obtain ⟨er₁⟩ := qrrFlowGRRGeneratedPull UR AR etR surR hQ.1 hR sqR (r.vcomp ev) cR
    X hX gX R₁ eR₁
  obtain ⟨r₂,R₂,hr₂,⟨eR₂⟩⟩ := exists_pushPull_generated_representation UR hRm W hW gW
    (isFiniteLocallyFree_pushPull UR hRm W hW gW)
  obtain ⟨er₂⟩ := qrrFlowGRRGeneratedPull UR AR etR surR hQ.1 hR sqR (r.vcomp ev) cR
    W hW gW R₂ eR₂
  let T : StableMapIndexResolution UR hRm V :=
    ⟨X,W,i,p,w,hs,hX,hW,gX,gW,R₁,R₂,⟨eR₁⟩,⟨eR₂⟩,r₁,r₂,hr₁,hr₂⟩
  refine ⟨P,T,?_⟩
  intro k m x
  have eq₁ := qrrFlowGRRGeneratedBranch π hC hQ data hL hR l r σ πL πR el er es ev X hX gX
    G₁ (stackFiniteLocallyFree_pullback fL.left L₁) (stackFiniteLocallyFree_pullback fR.left R₁)
    D₁ g₁ l₁ r₁ d₁ hg₁ (stackFiniteLocallyFree_pullback_rank fL.left L₁ l₁ hl₁)
    (stackFiniteLocallyFree_pullback_rank fR.left R₁ r₁ hr₁) hd₁ sq eg₁ el₁ er₁ ed₁ k m
  have eq₂ := qrrFlowGRRGeneratedBranch π hC hQ data hL hR l r σ πL πR el er es ev W hW gW
    G₂ (stackFiniteLocallyFree_pullback fL.left L₂) (stackFiniteLocallyFree_pullback fR.left R₂)
    D₂ g₂ l₂ r₂ d₂ hg₂ (stackFiniteLocallyFree_pullback_rank fL.left L₂ l₂ hl₂)
    (stackFiniteLocallyFree_pullback_rank fR.left R₂ r₂ hr₂) hd₂ sq eg₂ el₂ er₂ ed₂ k m
  refine Eq.trans ?_ (projG k m x)
  apply congrArg
  dsimp only [P,T]
  rw [eq₁,eq₂,← nodeEq k m]
  simp only [LinearMap.add_apply, LinearMap.sub_apply]
  abel

end HodgeAtoms
