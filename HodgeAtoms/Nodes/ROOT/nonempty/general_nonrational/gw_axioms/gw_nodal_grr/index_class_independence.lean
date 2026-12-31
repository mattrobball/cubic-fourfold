module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.Algebra.Homology.EssentiallySmall
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.chern_operation_total_zero
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import HodgeAtoms.Nodes.«def».stack_layer.stack_bundle_rank_on_connected_components
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import TauCeti.Algebra.Ring.Invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.part_a
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.part_b

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms.Stack

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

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

set_option quotPrecheck false in
/-- The small étale module of a Cartesian finite locally free module, over the ring-valued
structure sheaf used by direct images and pullbacks. -/
local notation "EtaleOf[" hX "]" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)

universe u


/-- Independence of the Chern character and total Chern class of the genus-zero index from the
globally generated two-term resolution, and their multiplicativity when the family of curves is
glued from two families along sections.

`π : C ⟶ M` is the family and `V` a finite locally free module on `Y`. A resolution of `V` is a short
exact sequence `0 ⟶ V ⟶ A ⟶ B ⟶ 0` (maps `a`, `b`) of finite locally free modules with `A`, `B`
generated by finitely many sections; `P_E = π_* f^* E`. The finite locally free module `P_E` on the
small étale site is represented by a Cartesian finite locally free module, which exists and can be
any one. Operations on `CH_*(M)_ℚ` are taken on each connected component `i : M' ⟶ M` with the rank
the bundle has there; this rank exists and is unique since a component is nonempty. The total Chern
class `c_t` is a power series with coefficients in `End(CH_*(M')_ℚ)` and is a unit, so its inverse
is `Ring.inverse`.

In the gluing part, `σ` together with the 2-isomorphisms `θ l : σ_l ≫ ν_l ≅ σ` is the common node
section, the `ν_l` are over `M` and the `σ_l` are sections up to 2-isomorphism, and the last map of
the gluing sequence is the difference of the restrictions
`ν_{l*} O_{C_l} ⟶ ν_{l*} σ_{l*} O_M ≅ σ_* O_M`. -/
@[blueprint "gw_nodal_grr.index_class_independence"]
theorem indexClassIndependence {C M : StackOver ℂₛ} {Y : Over ℂₛ}
    (π : StackOver.Hom C M) (f : StackInGroupoids.Hom C.X (schemeStack Y.left))
    (hC : IsDeligneMumford C.X)
    (hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M)
    (hProper : IsProperStack π.left)
    (hFlatFP : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) π.left)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    (V : ModEt[schemeStack Y.left])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) V) :
    let hY := schemeStack_isDeligneMumford Y.left
    let push {X X' : StackInGroupoids.{0}} (g : StackInGroupoids.Hom X' X)
        (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') : ModEt[X'] ⥤ ModEt[X] :=
      Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')
    let pull {X X' : StackInGroupoids.{0}} (g : StackInGroupoids.Hom X' X)
        (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') : ModEt[X] ⥤ ModEt[X'] :=
      Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')
    let P (E : ModEt[schemeStack Y.left]) : ModEt[M.X] :=
      (push π.left hM.1 hC).obj ((pull f hY hC).obj E)
    -- `0 ⟶ V ⟶ A ⟶ B ⟶ 0` is a resolution of `V`.
    let IsResolution (A B : ModEt[schemeStack Y.left]) (a : V ⟶ A) (b : A ⟶ B) : Prop :=
      (∃ w : a ≫ b = 0, (ShortComplex.mk a b w).ShortExact) ∧
      SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) A ∧
      SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) B ∧
      (∃ gen : A.GeneratingSections, gen.IsFiniteType) ∧
      (∃ gen : B.GeneratingSections, gen.IsFiniteType)
    -- `E` is a Cartesian finite locally free module representing the étale module `N`.
    let Represents (E : StackFiniteLocallyFreeModule M.X) (N : ModEt[M.X]) : Prop :=
      Nonempty (EtaleOf[hM.1] E ≅ N)
    -- `E` has rank `r` on the component `i : M' ⟶ M`.
    let HasRank {M' : StackOver ℂₛ} (i : StackOver.Hom M' M)
        (E : StackFiniteLocallyFreeModule M.X) (r : ℕ) : Prop :=
      ∀ (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((stackFiniteLocallyFree_pullback i.left E).pullback x).rank t = r
    -- (a) Independence of the resolution.
    (∀ (A B : Fin 2 → ModEt[schemeStack Y.left]) (a : ∀ k, V ⟶ A k) (b : ∀ k, A k ⟶ B k),
      (∀ k, IsResolution (A k) (B k) (a k) (b k)) →
      (∀ k, (∃ E, Represents E (P (A k))) ∧ ∃ E, Represents E (P (B k))) ∧
      ∀ (EA EB : Fin 2 → StackFiniteLocallyFreeModule M.X),
        (∀ k, Represents (EA k) (P (A k))) → (∀ k, Represents (EB k) (P (B k))) →
      ∀ (c : ConnectedComponents (StackPoints M.X)) (M' : StackOver ℂₛ) (i : StackOver.Hom M' M)
        (_ : IsStackConnectedComponentInclusion i.left c)
        (hM' : IsDeligneMumford M'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M' ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack M'),
      ∃ (rA rB : Fin 2 → ℕ) (hA : ∀ k, HasRank i (EA k) (rA k))
        (hB : ∀ k, HasRank i (EB k) (rB k)),
        let ch (E : StackFiniteLocallyFreeModule M.X) (r : ℕ) (hE : HasRank i E r) :=
          (dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left E) r hE
        let ct (E : StackFiniteLocallyFreeModule M.X) (r : ℕ) (hE : HasRank i E r) :
            PowerSeries (Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup M'.X m)) :=
          PowerSeries.mk
            (chernOperationTotal M' hM' (stackFiniteLocallyFree_pullback i.left E) r hE)
        (∀ (j : ℕ) (m : ℤ),
          ch _ _ (hA 0) j m - ch _ _ (hB 0) j m = ch _ _ (hA 1) j m - ch _ _ (hB 1) j m) ∧
        (∀ k, IsUnit (ct _ _ (hB k))) ∧
        ct _ _ (hA 0) * Ring.inverse (ct _ _ (hB 0)) =
          ct _ _ (hA 1) * Ring.inverse (ct _ _ (hB 1)) ∧
        -- The common value is the Chern character of the complex `[P_A ⟶ P_B]`.
        ∀ (k : Fin 2) (K : CochainComplex (SheafOfModules.{0}
            (ringCatSheaf (StackBigFlatSite.structureSheaf M'.X.toSchPseudofunctor
              M'.X.isGroupoid))) ℤ) [K.IsStrictlyGE 0] [K.IsStrictlyLE 1]
          (E : ℤ → StackFiniteLocallyFreeModule M'.X) (e : ∀ n, (E n).carrier ≅ K.X n)
          (r : ℤ → ℕ)
          (hr : ∀ (n : ℤ) (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
            ((E n).pullback x).rank t = r n),
          E 0 = stackFiniteLocallyFree_pullback i.left (EA k) →
          E 1 = stackFiniteLocallyFree_pullback i.left (EB k) →
          ∀ (j : ℕ) (m : ℤ), (dmStackChernCharacter M' hM').2.2 K 0 1 E e r hr j m =
            ch _ _ (hA k) j m - ch _ _ (hB k) j m) ∧
    -- (b) Gluing at a node.
    (∀ (C' : Fin 2 → StackOver ℂₛ) (π' : ∀ l, StackOver.Hom (C' l) M)
      (hC' : ∀ l, IsDeligneMumford (C' l).X)
      (_ : ∀ l, IsProperStack (π' l).left)
      (_ : ∀ l, IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation))
        (π' l).left)
      (_ : ∀ (l : Fin 2) (k : Type) [Field k] [IsAlgClosed k]
        (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
        ∃ (R : SpaceRep (π' l).left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
          (e : R.space ≅ yoneda.obj D),
          e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
            IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj
              (SheafOfModules.unit D.ringCatSheaf)))
      (ν : ∀ l, StackInGroupoids.Hom (C' l).X C.X)
      (_ : ∀ l, IsRepresentableWith
        (fun {Z : SchemePresheaf.{0}} {T : Scheme.{0}} (q : Z ⟶ yoneda.obj T) =>
          ∃ (U : Scheme.{0}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
        (ν l))
      (_ : ∀ l, Nonempty (Cell((C' l).X,M.X;(ν l).vcomp π.left,(π' l).left)))
      (σ' : ∀ l, StackInGroupoids.Hom M.X (C' l).X)
      (_ : ∀ l, Nonempty (Cell(M.X,M.X;(σ' l).vcomp (π' l).left,
        Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor)))
      (σ : StackInGroupoids.Hom M.X C.X)
      (θ : ∀ l, Cell(M.X,C.X;(σ' l).vcomp (ν l),σ)),
      let res (l : Fin 2) : (push (ν l) hC (hC' l)).obj (𝟙_ (ModEt[(C' l).X])) ⟶
          (push σ hC hM.1).obj (𝟙_ (ModEt[M.X])) :=
        (push (ν l) hC (hC' l)).map (moduleDirectImageLaxMonoidalEpsilon
            (inducedEtaleRingedToposMorphism (σ' l) (hC' l) hM.1)) ≫
          (moduleDirectImageCompIso (inducedEtaleRingedToposMorphism (ν l) hC (hC' l))
            (inducedEtaleRingedToposMorphism (σ' l) (hC' l) hM.1)).hom.app _ ≫
          (moduleDirectImageTwoIso
            (etaleRingedToposCompositionIso (ν l) (σ' l) hC (hC' l) hM.1)).hom.app _ ≫
          (moduleDirectImageTwoIso (etaleRingedToposTwoCellIso hC hM.1 (θ l))).inv.app _
      let incl : 𝟙_ (ModEt[C.X]) ⟶
          (push (ν 0) hC (hC' 0)).obj (𝟙_ (ModEt[(C' 0).X])) ⊞
            (push (ν 1) hC (hC' 1)).obj (𝟙_ (ModEt[(C' 1).X])) :=
        biprod.lift
          (moduleDirectImageLaxMonoidalEpsilon
            (inducedEtaleRingedToposMorphism (ν 0) hC (hC' 0)))
          (moduleDirectImageLaxMonoidalEpsilon
            (inducedEtaleRingedToposMorphism (ν 1) hC (hC' 1)))
      (∃ w : incl ≫ biprod.desc (res 0) (-res 1) = 0,
        (ShortComplex.mk incl (biprod.desc (res 0) (-res 1)) w).ShortExact) →
      let P' (l : Fin 2) (E : ModEt[schemeStack Y.left]) : ModEt[M.X] :=
        (push (π' l).left hM.1 (hC' l)).obj ((pull ((ν l).vcomp f) hY (hC' l)).obj E)
      let evV : ModEt[M.X] := (pull (σ.vcomp f) hY hM.1).obj V
      ∀ (A B : ModEt[schemeStack Y.left]) (a : V ⟶ A) (b : A ⟶ B), IsResolution A B a b →
      ((∃ E, Represents E (P A)) ∧ (∃ E, Represents E (P B)) ∧
        (∀ l, (∃ E, Represents E (P' l A)) ∧ ∃ E, Represents E (P' l B)) ∧
        ∃ E, Represents E evV) ∧
      ∀ (EA EB EV : StackFiniteLocallyFreeModule M.X)
        (EA' EB' : Fin 2 → StackFiniteLocallyFreeModule M.X),
        Represents EA (P A) → Represents EB (P B) → Represents EV evV →
        (∀ l, Represents (EA' l) (P' l A)) → (∀ l, Represents (EB' l) (P' l B)) →
      ∀ (c : ConnectedComponents (StackPoints M.X)) (M' : StackOver ℂₛ) (i : StackOver.Hom M' M)
        (_ : IsStackConnectedComponentInclusion i.left c)
        (hM' : IsDeligneMumford M'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M' ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack M'),
      ∃ (rA rB rV : ℕ) (rA' rB' : Fin 2 → ℕ) (hA : HasRank i EA rA) (hB : HasRank i EB rB)
        (hEV : HasRank i EV rV) (hA' : ∀ l, HasRank i (EA' l) (rA' l))
        (hB' : ∀ l, HasRank i (EB' l) (rB' l)),
        let ch (E : StackFiniteLocallyFreeModule M.X) (r : ℕ) (hE : HasRank i E r) :=
          (dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left E) r hE
        let ct (E : StackFiniteLocallyFreeModule M.X) (r : ℕ) (hE : HasRank i E r) :
            PowerSeries (Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup M'.X m)) :=
          PowerSeries.mk
            (chernOperationTotal M' hM' (stackFiniteLocallyFree_pullback i.left E) r hE)
        (∀ (j : ℕ) (m : ℤ),
          ch _ _ hA j m - ch _ _ hB j m =
            (ch _ _ (hA' 0) j m - ch _ _ (hB' 0) j m) +
              (ch _ _ (hA' 1) j m - ch _ _ (hB' 1) j m) - ch _ _ hEV j m) ∧
        IsUnit (ct _ _ hB) ∧ (∀ l, IsUnit (ct _ _ (hB' l))) ∧ IsUnit (ct _ _ hEV) ∧
        ct _ _ hA * Ring.inverse (ct _ _ hB) =
          (ct _ _ (hA' 0) * Ring.inverse (ct _ _ (hB' 0))) *
            (ct _ _ (hA' 1) * Ring.inverse (ct _ _ (hB' 1))) * Ring.inverse (ct _ _ hEV)) := by
  intro hY push pull P IsResolution Represents HasRank
  constructor
  · intro A B a b hres
    exact (partA_resolution_independence π f hC hM hProper hFlatFP hFibre V hV) A B a b hres
  · intro C' π' hC' hProper' hFlatFP' hFibre' ν hνFin haν σ' hbσ' σ θ res incl hglue
    obtain ⟨wGlue, hGlueExact⟩ := hglue
    have haCell : ∀ l, Cell((C' l).X,M.X;(ν l).vcomp π.left,(π' l).left) :=
      fun l => Classical.choice (haν l)
    have hbCell : ∀ l, Cell(M.X,M.X;(σ' l).vcomp (π' l).left,
        Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor) :=
      fun l => Classical.choice (hbσ' l)
    let T : ShortComplex (ModEt[C.X]) :=
      ShortComplex.mk incl (biprod.desc (res 0) (-res 1)) wGlue
    have hT : T.ShortExact := hGlueExact
    let i1 : T.X₁ ≅ 𝟙_ (ModEt[C.X]) := Iso.refl _
    let i2 : T.X₂ ≅
        (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (ν 0) hC (hC' 0))).obj
            (𝟙_ (ModEt[(C' 0).X])) ⊞
          (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (ν 1) hC (hC' 1))).obj
            (𝟙_ (ModEt[(C' 1).X])) := Iso.refl _
    let i3 : T.X₃ ≅
        (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism σ hC hM.1)).obj
          (𝟙_ (ModEt[M.X])) := Iso.refl _
    intro P' evV A B a b hres
    exact partB_gluing_independence π f hC hM hProper hFlatFP hFibre V hV
      C' π' hC' hProper' hFlatFP' hFibre' ν haCell σ' hbCell σ θ T hT i1 i2 i3
      A B a b hres

end HodgeAtoms.Stack

