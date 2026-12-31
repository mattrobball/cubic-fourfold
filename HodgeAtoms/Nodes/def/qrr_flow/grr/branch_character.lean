module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sequence
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.normalization_character
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.split_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.index_stabilize
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsExactness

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

/-- Transport an exact sequence of represented direct images to
the small etale modules used by the Chow character operations. -/
theorem qrrFlowGRRRealizedSequence (X : StackInGroupoids.{0})
    (G L R D : StackFiniteLocallyFreeModule X) (S : ShortComplex (ModEt[X]))
    (hs : S.ShortExact) :
    let F := SheafOfModules.restrictScalars.{1} (structureSheafComparison X).hom
    let A := fun E : StackFiniteLocallyFreeModule X => stackFiniteLocallyFree_toEtale E
    ∀ (_ : F.obj (A G) ≅ S.X₁) (_ : F.obj (A L) ⊞ F.obj (A R) ≅ S.X₂)
      (_ : F.obj (A D) ≅ S.X₃),
    ∃ (i : A G ⟶ A L ⊞ A R) (p : A L ⊞ A R ⟶ A D)
      (w : i ≫ p = 0), (ShortComplex.mk i p w).ShortExact := by
  intro F A eG eB eD
  have compare {C D : Type 2} [Category.{1} C] [Category.{1} D]
      [Preadditive C] [Preadditive D] (T : C ⥤ D) [T.IsEquivalence]
      [T.PreservesZeroMorphisms] (U V : C) [HasBinaryBiproduct U V]
      [HasBinaryBiproduct (T.obj U) (T.obj V)] :
      Nonempty (T.obj (U ⊞ V) ≅ T.obj U ⊞ T.obj V) := by
    have := preservesBinaryBiproducts_of_preservesBinaryProducts T
    exact ⟨T.mapBiprod U V⟩
  have : F.IsEquivalence := Stacks.SheafOfModules.isEquivalence_restrictScalars _
  obtain ⟨j⟩ := compare F (A L) (A R)
  obtain ⟨e⟩ := toEtale_biprod_iso L R
  obtain ⟨i,p,w,h⟩ := qrrFlowZero_restrict X S hs G (stackFiniteLocallyFree_biprod L R) D
    eG (F.mapIso e ≪≫ j ≪≫ eB) eD
  exact exists_shortExact_of_iso h (Iso.refl (A G)) e.symm (Iso.refl (A D))

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback


set_option backward.isDefEq.respectTransparency false
/-- The character of a represented direct image on the glued family
is the sum on the two branches minus the node character. -/
theorem qrrFlowGRRBranchCharacter {C M : StackOver (Spec (.of ℂ))}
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
    (hac : StackFibreAcyclic π hC hM N) (hQ : IsSeparatedDMFiniteType M)
    (G E H D : StackFiniteLocallyFreeModule M.X) (mG mE mH mD : ℕ)
    (hg : ∀ x t, (G.pullback x).rank t = mG) (he : ∀ x t, (E.pullback x).rank t = mE)
    (hh : ∀ x t, (H.pullback x).rank t = mH) (hd : ∀ x t, (D.pullback x).rank t = mD) :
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
      let F := SheafOfModules.restrictScalars.{1} (structureSheafComparison M.X).hom
      ∀ (_ : F.obj (stackFiniteLocallyFree_toEtale G) ≅ P.obj N)
        (_ : F.obj (stackFiniteLocallyFree_toEtale E) ≅ PL.obj NL)
        (_ : F.obj (stackFiniteLocallyFree_toEtale H) ≅ PR.obj NR)
        (_ : F.obj (stackFiniteLocallyFree_toEtale D) ≅ NZ) (k : ℕ) (m : ℤ),
      (dmStackChernCharacter M hQ).1 G mG hg k m =
        (dmStackChernCharacter M hQ).1 E mE he k m +
        (dmStackChernCharacter M hQ).1 H mH hh k m -
        (dmStackChernCharacter M hQ).1 D mD hd k m := by
  intro A B Z left right node NL NR NZ PL PR P a b f g sq hf F eG eE eH eD k m
  obtain ⟨i,p,w,hs⟩ := qrrFlowGRRBranchSequence π hC hM data hL hR l r σ πL πR el er es N hN hac sq
  obtain ⟨u,v,z,h⟩ := qrrFlowGRRRealizedSequence M.X G E H D _ hs eG (biprod.mapIso eE eH) eD
  exact qrrFlowGRRNormalizationCharacter M hQ G E H D mG mE mH mD hg he hh hd u v z h k m

end HodgeAtoms
