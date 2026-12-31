module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation
public import HodgeAtoms.Nodes.Concepts.marked_curve_infinitesimal_lifts
public import HodgeAtoms.Nodes.Concepts.scheme_section_cotangent_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Relative
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Functoriality
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.DifferentialSections
import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine.api
public import StacksFrontier.Topology.Sheaves.Modules.Differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.scheme_section_cotangent_is_invertible
public import TauCeti.RingTheory.Derivation.TrivSqZeroExt
public import Mathlib.RingTheory.Kaehler.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections HodgeAtoms.Nodes.Concepts

namespace HodgeAtoms.Stack

universe u

variable {n : ℕ} (i : Fin n)
    (hG : IsGroupoidValued (markedCurveStack.{u} n))
    (hS : (markedCurveStack.{u} n).IsStack Scheme.fppfTopology)

set_option quotPrecheck false in
local notation "Curves" => (⟨markedCurveStack n, hG, hS⟩ : StackInGroupoids)

/-! ## Relative cotangent calculus: the two presentations of the sheaf of relative differentials

The construction of the relative cotangent line on the stack pulls back sheaves of modules
along the charts given by `MarkedCurveFamily.etaleLocally`. The sheaf of relative
differentials appears in two presentations in the libraries: the project's
`gwMarkedSectionCotangentLine` pulls back the sheafification of the presheaf of Kähler
differentials, while the base-change isomorphism for differentials
(`Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap`, Tag 01V0) is carried by
`Scheme.Hom.relativeDifferentials`, the corepresenting object of the derivations functor.
This section identifies the two canonically, via the universal property of the
sheafification of the sectionwise differentials. -/

variable {S U M : Scheme.{u}} (π : U ⟶ M)

/-- The sheaf of relative differentials of `π`, as a sheaf of modules on `U`: the
sheafification of the presheaf of relative Kähler differentials. -/
@[no_expose]
noncomputable def gwCotangentΩ : U.Modules :=
  (PresheafOfModules.sheafification (𝟙 U.ringCatSheaf.obj)).obj
    (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
      (Stacks.AlgebraicGeometry.inverseImageStructureMap π).hom)

/-- The universal derivation from the sheaf of relative differentials of `π` into its
module: the postcomposition of the universal presheaf derivation with the unit of the
sheafification adjunction. -/
@[no_expose]
noncomputable def gwUniversalDerivation :
    _root_.Stacks.AlgebraicGeometry.SheafOfModules.SheafDerivation (Stacks.AlgebraicGeometry.inverseImageStructureMap π)
      (gwCotangentΩ π) :=
  (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' (Stacks.AlgebraicGeometry.inverseImageStructureMap π).hom).postcomp
    ((PresheafOfModules.sheafificationAdjunction (𝟙 U.ringCatSheaf.obj)).unit.app _)

/-- The sheafified universal presheaf derivation is universal among derivations into sheaves of
modules: the sheafified differentials corepresent the derivations functor. -/
theorem gwUniversalDerivation_isUniversal :
    _root_.Stacks.AlgebraicGeometry.SheafOfModules.IsUniversal (gwUniversalDerivation π) := by
  let P := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' (Stacks.AlgebraicGeometry.inverseImageStructureMap π).hom
  let S : U.Modules := (PresheafOfModules.sheafification (𝟙 U.ringCatSheaf.obj)).obj P
  let dP := PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' (Stacks.AlgebraicGeometry.inverseImageStructureMap π).hom
  let η : P ⟶ (SheafOfModules.forget U.ringCatSheaf).obj S :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 U.ringCatSheaf.obj)).unit.app P
  let dS : _root_.Stacks.AlgebraicGeometry.SheafOfModules.SheafDerivation (X := U.carrier)
      (O₁ := (TopCat.Sheaf.pullback CommRingCat π.base).obj M.sheaf) (O₂ := U.sheaf)
      (Stacks.AlgebraicGeometry.inverseImageStructureMap π) S :=
    dP.postcomp η
  change _root_.Stacks.AlgebraicGeometry.SheafOfModules.IsUniversal dS
  intro F D
  let e := PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' (Stacks.AlgebraicGeometry.inverseImageStructureMap π).hom
  let g : P ⟶ F.val := e.desc D
  let f : S ⟶ F := (PresheafOfModules.sheafificationHomEquiv (𝟙 U.ringCatSheaf.obj)).symm g
  have hf : (dS.postcomp f.val : _root_.Stacks.AlgebraicGeometry.SheafOfModules.SheafDerivation (X := U.carrier)
      (O₁ := (TopCat.Sheaf.pullback CommRingCat π.base).obj M.sheaf) (O₂ := U.sheaf)
      (Stacks.AlgebraicGeometry.inverseImageStructureMap π) F) = D := by
    change dP.postcomp (η ≫ f.val) = D
    have hmap : η ≫ f.val = g := by
      change PresheafOfModules.sheafificationHomEquiv (𝟙 U.ringCatSheaf.obj) f = g
      exact Equiv.apply_symm_apply _ g
    rw [hmap]
    exact e.fac D
  refine ⟨f, hf, fun f' hf' ↦ (PresheafOfModules.sheafificationHomEquiv
      (𝟙 U.ringCatSheaf.obj)).injective (e.postcomp_injective _ _ ?_)⟩
  ext X x
  exact (PresheafOfModulesOfCommRing.Derivation.congr_d hf' x).trans
    (PresheafOfModulesOfCommRing.Derivation.congr_d hf x).symm

theorem gwUniversalDerivation_postcomp_congr {F N : U.Modules}
    {d d' : _root_.Stacks.AlgebraicGeometry.SheafOfModules.SheafDerivation (Stacks.AlgebraicGeometry.inverseImageStructureMap π) F}
    (h : d = d') (α : F ⟶ N) : d.postcomp α.val = d'.postcomp α.val := by
  rw [h]

theorem gwUniversalDerivation_postcomp_comp {G H : U.Modules}
    (α : gwCotangentΩ π ⟶ G) (β : G ⟶ H) :
    (gwUniversalDerivation π).postcomp (α ≫ β).val =
      ((gwUniversalDerivation π).postcomp α.val).postcomp β.val := rfl

theorem gwUniversalDerivation_postcomp_id :
    (gwUniversalDerivation π).postcomp
        ((𝟙 (gwCotangentΩ π) : gwCotangentΩ π ⟶ gwCotangentΩ π).val) =
      gwUniversalDerivation π := rfl

theorem eq_of_postcomp_eq_gwUniversalDerivation {F : U.Modules}
    {α β : gwCotangentΩ π ⟶ F}
    (h : (gwUniversalDerivation π).postcomp α.val =
      (gwUniversalDerivation π).postcomp β.val) : α = β := by
  set D := (gwUniversalDerivation π).postcomp β.val with hD
  refine (gwUniversalDerivation_isUniversal π F D).unique h rfl

/-- The canonical morphism from the sheafified presheaf of differentials to the
`Scheme.Hom.relativeDifferentials` sheaf: the unique one carrying the universal derivation of the
former to that of the latter. -/
@[no_expose]
noncomputable def gwToRelativeDifferentials :
    gwCotangentΩ π ⟶ _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials π :=
  (gwUniversalDerivation_isUniversal π
    (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials π)
    (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation π)).exists.choose

/-- The defining property of `gwToRelativeDifferentials`. -/
theorem gwUniversalDerivation_postcomp_gwToRelativeDifferentials :
    (gwUniversalDerivation π).postcomp (SheafOfModules.Hom.val (gwToRelativeDifferentials π)) =
      _root_.Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation π :=
  (gwUniversalDerivation_isUniversal π _ _).exists.choose_spec

/-- The canonical morphism in the other direction. -/
@[no_expose]
noncomputable def ofRelativeDifferentials :
    _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials π ⟶ gwCotangentΩ π :=
  (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.existsUnique_hom_relativeDifferentials π
    (gwCotangentΩ π) (gwUniversalDerivation π)).exists.choose

/-- The defining property of `ofRelativeDifferentials`. -/
theorem universalRelativeDerivation_postcomp_ofRelativeDifferentials :
    (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation π).postcomp
        (SheafOfModules.Hom.val (ofRelativeDifferentials π)) = gwUniversalDerivation π :=
  (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.existsUnique_hom_relativeDifferentials π _ _).exists.choose_spec

/-- The two sheaves of relative differentials of the morphism of schemes `π` are canonically
isomorphic, by uniqueness of the representing object of the derivations functor. This is the
bridge along which the base-change isomorphism for differentials
(`Scheme.Hom.relativeDifferentialsMap`) reaches the project's
`gwMarkedSectionCotangentLine`. -/
@[no_expose]
noncomputable def gwCotangentΩIsoRelativeDifferentials :
    gwCotangentΩ π ≅ _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials π where
  hom := gwToRelativeDifferentials π
  inv := ofRelativeDifferentials π
  hom_inv_id :=
    eq_of_postcomp_eq_gwUniversalDerivation π
      ((gwUniversalDerivation_postcomp_comp π (gwToRelativeDifferentials π)
            (ofRelativeDifferentials π)).trans
          (((gwUniversalDerivation_postcomp_congr π
                (gwUniversalDerivation_postcomp_gwToRelativeDifferentials π)
                (ofRelativeDifferentials π)).trans
              (universalRelativeDerivation_postcomp_ofRelativeDifferentials π)).trans
            (gwUniversalDerivation_postcomp_id π).symm))
  inv_hom_id :=
    _root_.Stacks.AlgebraicGeometry.Scheme.Hom.eq_of_postcomp_eq_universalRelativeDerivation π
      (((_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDerivation_postcomp_comp _ _
            (ofRelativeDifferentials π)
            (gwToRelativeDifferentials π)).trans
          (((_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDerivation_postcomp_congr _
                (universalRelativeDerivation_postcomp_ofRelativeDifferentials π)
                (gwToRelativeDifferentials π)).trans
              (gwUniversalDerivation_postcomp_gwToRelativeDifferentials π)).trans
            (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDerivation_postcomp_id _ _).symm)))
/-- The two maps between the sheafified relative differentials and the corepresenting
relative differential sheaf are mutually inverse. -/
theorem gwToRelativeDifferentials_comp_ofRelativeDifferentials
    {U M : Scheme.{u}} (π : U ⟶ M) :
    gwToRelativeDifferentials π ≫ ofRelativeDifferentials π = 𝟙 (gwCotangentΩ π) :=
  (gwCotangentΩIsoRelativeDifferentials π).hom_inv_id

/-- The two maps between the sheafified relative differentials and the corepresenting
relative differential sheaf are mutually inverse. -/
theorem ofRelativeDifferentials_comp_gwToRelativeDifferentials
    {U M : Scheme.{u}} (π : U ⟶ M) :
    ofRelativeDifferentials π ≫ gwToRelativeDifferentials π =
      𝟙 (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials π) :=
  (gwCotangentΩIsoRelativeDifferentials π).inv_hom_id

/-- A map of coefficient modules induces a map of the relative lifts of the marking,
by the induced map of split square-zero extensions. -/
@[no_expose]
noncomputable def markedCurveInfinitesimalLiftsMap {R : CommRingCat.{u}} {n : ℕ}
    (C : MarkedCurveFamily (Spec R) n) (i : Fin n) {N P : ModuleCat.{u} R} (f : N ⟶ P) :
    markedCurveInfinitesimalLifts C i N → markedCurveInfinitesimalLifts C i P := by
  letI : Module (MulOpposite R) N := Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  letI : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  letI : Module (MulOpposite R) P := Module.compHom P (RingEquiv.toOpposite R).symm.toRingHom
  letI : IsCentralScalar R P := ⟨fun _ _ => rfl⟩
  intro v
  let g : TrivSqZeroExt R N →+* TrivSqZeroExt R P := (TrivSqZeroExt.map f.hom).toRingHom
  let φ : Spec (CommRingCat.of (TrivSqZeroExt R P)) ⟶ Spec (CommRingCat.of (TrivSqZeroExt R N)) :=
    Spec.map (CommRingCat.ofHom g)
  refine ⟨C.space.left.obj.map φ.op v.1, ?_, ?_⟩
  · have hnat := C.space.hom.hom.naturality φ.op
    have happ : (C.space.hom.hom.app (op (Spec (CommRingCat.of (TrivSqZeroExt R P)))))
        (C.space.left.obj.map φ.op v.1) =
        (AlgSpace.ofScheme.obj (Spec R)).obj.map φ.op
          ((C.space.hom.hom.app (op (Spec (CommRingCat.of (TrivSqZeroExt R N))))) v.1) :=
      congrArg (fun k => k v.1) hnat
    rw [happ, v.2.1]
    have hbase : CommRingCat.ofHom (TrivSqZeroExt.inlHom R N) ≫ CommRingCat.ofHom g =
        CommRingCat.ofHom (TrivSqZeroExt.inlHom R P) := by
      rw [← CommRingCat.ofHom_comp]
      congr 1
      apply RingHom.ext
      intro r
      rw [RingHom.comp_apply, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.inlHom_apply]
      exact TrivSqZeroExt.map_inl f.hom r
    change φ ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R N)) =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R P))
    exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map hbase)
  · have hzero : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R P).toRingHom) ≫ φ =
        Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R N).toRingHom) := by
      have hbase : CommRingCat.ofHom g ≫
          CommRingCat.ofHom (TrivSqZeroExt.fstHom R R P).toRingHom =
          CommRingCat.ofHom (TrivSqZeroExt.fstHom R R N).toRingHom := by
        rw [← CommRingCat.ofHom_comp]
        congr 1
        apply RingHom.ext
        intro x
        have h1 : (TrivSqZeroExt.fstHom R R P).toRingHom (g x) = (g x).fst :=
          TrivSqZeroExt.fstHom_apply R R P (g x)
        have h2 : (TrivSqZeroExt.fstHom R R N).toRingHom x = x.fst :=
          TrivSqZeroExt.fstHom_apply R R N x
        rw [RingHom.comp_apply, h1, h2]
        exact TrivSqZeroExt.fst_map f.hom x
      exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map hbase)
    have hzero_op : φ.op ≫
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R P).toRingHom)).op =
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R N).toRingHom)).op := by
      rw [← op_comp, hzero]
    have hstep : C.space.left.obj.map (φ.op ≫
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R P).toRingHom)).op) v.1 =
        C.space.left.obj.map
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R P).toRingHom)).op
          (C.space.left.obj.map φ.op v.1) := by
      rw [Functor.map_comp, types_comp_apply]
    rw [← hstep, hzero_op]
    exact v.2.2

theorem markedCurveInfinitesimalLiftsMap_id {R : CommRingCat.{u}} {n : ℕ}
    (C : MarkedCurveFamily (Spec R) n) (i : Fin n) (N : ModuleCat.{u} R) :
    markedCurveInfinitesimalLiftsMap C i (𝟙 N) = 𝟙 (markedCurveInfinitesimalLifts C i N) := by
  funext v
  letI : Module (MulOpposite R) N := Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  letI : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  apply Subtype.ext
  show C.space.left.obj.map (Spec.map (CommRingCat.ofHom
    (TrivSqZeroExt.map (ModuleCat.Hom.hom (𝟙 N))).toRingHom)).op v.1 = v.1
  have hg : (TrivSqZeroExt.map (ModuleCat.Hom.hom (𝟙 N))).toRingHom = RingHom.id _ := by
    rw [show ModuleCat.Hom.hom (𝟙 N) = LinearMap.id from rfl, TrivSqZeroExt.map_id]
    exact AlgHom.id_toRingHom R (TrivSqZeroExt R N)
  rw [hg, CommRingCat.ofHom_id, Spec.map_id, op_id, CategoryTheory.Functor.map_id]
  rfl

theorem markedCurveInfinitesimalLiftsMap_comp {R : CommRingCat.{u}} {n : ℕ}
    (C : MarkedCurveFamily (Spec R) n) (i : Fin n) {N P Q : ModuleCat.{u} R}
    (f : N ⟶ P) (h : P ⟶ Q) :
    markedCurveInfinitesimalLiftsMap C i (f ≫ h) =
      markedCurveInfinitesimalLiftsMap C i h ∘ markedCurveInfinitesimalLiftsMap C i f := by
  funext v
  letI : Module (MulOpposite R) N := Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  letI : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  letI : Module (MulOpposite R) P := Module.compHom P (RingEquiv.toOpposite R).symm.toRingHom
  letI : IsCentralScalar R P := ⟨fun _ _ => rfl⟩
  letI : Module (MulOpposite R) Q := Module.compHom Q (RingEquiv.toOpposite R).symm.toRingHom
  letI : IsCentralScalar R Q := ⟨fun _ _ => rfl⟩
  apply Subtype.ext
  have hg : (TrivSqZeroExt.map (f ≫ h).hom).toRingHom =
      (TrivSqZeroExt.map h.hom).toRingHom.comp (TrivSqZeroExt.map f.hom).toRingHom := by
    apply RingHom.ext
    intro x
    apply TrivSqZeroExt.ext
    · simp [TrivSqZeroExt.fst_map]
    · simp [TrivSqZeroExt.snd_map]
  show C.space.left.obj.map (Spec.map (CommRingCat.ofHom
      (TrivSqZeroExt.map (f ≫ h).hom).toRingHom)).op v.1 =
    C.space.left.obj.map (Spec.map (CommRingCat.ofHom
        (TrivSqZeroExt.map h.hom).toRingHom)).op
      (C.space.left.obj.map (Spec.map (CommRingCat.ofHom
        (TrivSqZeroExt.map f.hom).toRingHom)).op v.1)
  have hop : (Spec.map (CommRingCat.ofHom
        (TrivSqZeroExt.map (f ≫ h).hom).toRingHom)).op =
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map f.hom).toRingHom)).op ≫
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map h.hom).toRingHom)).op := by
    rw [show CommRingCat.ofHom (TrivSqZeroExt.map (f ≫ h).hom).toRingHom =
        CommRingCat.ofHom (TrivSqZeroExt.map f.hom).toRingHom ≫
          CommRingCat.ofHom (TrivSqZeroExt.map h.hom).toRingHom from by
      rw [hg, CommRingCat.ofHom_comp], Spec.map_comp, op_comp]
  rw [hop, Functor.map_comp, types_comp_apply]

/-- The marked cotangent line of a pointed prestable family is invertible: the
marking lies in the smooth locus, where the family is smooth of relative dimension one.
Stated over a general base scheme, since the charts supplied by
`MarkedCurveFamily.etaleLocally` live over the cover, not over affine schemes. -/
theorem gwMarkedSectionCotangentLine_isInvertible_ofPointed
    {S' : Scheme.{u}} {n : ℕ} (P : PointedPrestableFamily S' n) (i : Fin n) :
    TauCeti.SheafOfModules.IsInvertible.{u, u, u}
      (HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine.{u} P.toBase (P.marking i)) :=
  HodgeAtoms.schemeSectionCotangent_isInvertible P.toBase (P.marking i)
    inferInstance (P.marking_comp_toBase i)
    ⟨P.toBase.smoothLocus, P.range_marking_subset_smoothLocus i, inferInstance⟩

/-- Affine form of the universal property of the marked cotangent line: lifts of a section
of an `R`-algebra to the trivial square-zero extension `R ⊕ M` are the `A`-linear maps out of
the Kähler differentials `Ω[A⁄R]`. -/
@[no_expose]
noncomputable def sectionLiftsEquivKaehler
    {R A M : Type u} [CommRing R] [CommRing A] [Algebra R A] [Algebra A R]
    [IsScalarTower R A R]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [IsScalarTower A R M]
    [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] [IsScalarTower R Rᵐᵒᵖ M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
    [IsScalarTower A Rᵐᵒᵖ M] :
    (Ω[A⁄R] →ₗ[A] M) ≃
      {ψ : A →ₐ[R] TrivSqZeroExt R M //
        (TrivSqZeroExt.fstHom R R M).comp ψ = IsScalarTower.toAlgHom R A R} :=
  (KaehlerDifferential.linearMapEquivDerivation R A).toEquiv.trans
    (TauCeti.derivationToTrivSqZeroExtEquivLift R A R)

/-! ## Base change of the marked-section cotangent line along cartesian squares

For a cartesian square of total spaces with compatible markings, the canonical morphism
`schemeSectionCotangentPullback` of pulled-back marked-section cotangent lines is an
isomorphism: through the canonical isomorphism `gwCotangentΩIsoRelativeDifferentials` between
the two presentations of the relative differentials, it is identified with the base-change
isomorphism of Stacks Tag 01V0, followed by the canonical isomorphisms attached to the
sections and to compositions of module pullbacks. -/

/-- The canonical pullback morphism of marked-section cotangent lines attached to a cartesian
square of total spaces is an isomorphism. -/
theorem schemeSectionCotangentPullback_isIso_of_isPullback
    {S U M S' U' M' : Scheme.{u}}
    (π : U ⟶ M) (σ : S ⟶ U)
    (π' : U' ⟶ M') (σ' : S' ⟶ U')
    (f : S' ⟶ S) (φ : U' ⟶ U) (g : M' ⟶ M)
    (hπ : φ ≫ π = π' ≫ g) (hσ : σ' ≫ φ = f ≫ σ)
    (hcart : IsPullback φ π' π g) :
    IsIso (schemeSectionCotangentPullback π σ π' σ' f φ g hπ hσ) := by
  classical
  -- Local copies of the constituents of `schemeSectionCotangentPullback`.
  let α : (TopCat.Sheaf.pullback CommRingCat π.base).obj M.sheaf ⟶ U.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat π.base).homEquiv
      M.sheaf U.sheaf).symm ⟨π.c⟩
  let α' : (TopCat.Sheaf.pullback CommRingCat π'.base).obj M'.sheaf ⟶ U'.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat π'.base).homEquiv
      M'.sheaf U'.sheaf).symm ⟨π'.c⟩
  let Ω : U.Modules := gwCotangentΩ π
  let Ω' : U'.Modules := gwCotangentΩ π'
  let d' : PresheafOfModulesOfCommRing.Derivation' (R := U'.sheaf.obj) Ω'.val α'.hom :=
    gwUniversalDerivation π'
  let pushΩ' : U.Modules := (Scheme.Modules.pushforward φ).obj Ω'
  let adjπ := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat π.base
  let adjπ' := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat π'.base
  let F := (TopCat.Sheaf.pullback CommRingCat π'.base).obj M'.sheaf
  let η' : M'.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat π'.base).obj F :=
    adjπ'.unit.app M'.sheaf
  have hpre : ∀ V : M.Opens,
      (Opens.map π'.base).obj ((Opens.map g.base).obj V) =
        (Opens.map φ.base).obj ((Opens.map π.base).obj V) := by
    intro V
    change (Opens.map (π' ≫ g).base).obj V = (Opens.map (φ ≫ π).base).obj V
    rw [hπ]
  let eComp : (TopCat.Sheaf.pushforward CommRingCat g.base).obj
      ((TopCat.Sheaf.pushforward CommRingCat π'.base).obj F) ⟶
      (TopCat.Sheaf.pushforward CommRingCat π.base).obj
        ((TopCat.Sheaf.pushforward CommRingCat φ.base).obj F) :=
    { hom :=
        { app := fun V => eqToHom (congrArg (fun W => F.obj.obj (op W)) (hpre V.unop))
          naturality := fun V W r => by
            change F.obj.map ((Opens.map π'.base).map ((Opens.map g.base).map r.unop)).op ≫
                eqToHom (congrArg (fun W => F.obj.obj (op W)) (hpre W.unop)) =
              eqToHom (congrArg (fun W => F.obj.obj (op W)) (hpre V.unop)) ≫
                F.obj.map ((Opens.map φ.base).map ((Opens.map π.base).map r.unop)).op
            have hr : (Opens.map φ.base).map ((Opens.map π.base).map r.unop) ≫
                eqToHom (hpre V.unop).symm =
                eqToHom (hpre W.unop).symm ≫
                  (Opens.map π'.base).map ((Opens.map g.base).map r.unop) := by
              apply Subsingleton.elim
            have hrop := congrArg (fun k => F.obj.map k.op) hr
            simpa [Functor.map_comp, eqToHom_map] using hrop.symm } }
  let gc : M.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat g.base).obj M'.sheaf := ⟨g.c⟩
  let φc : U.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat φ.base).obj U'.sheaf := ⟨φ.c⟩
  let β : (TopCat.Sheaf.pullback CommRingCat π.base).obj M.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat φ.base).obj F :=
    (adjπ.homEquiv _ _).symm
      (gc ≫ (TopCat.Sheaf.pushforward CommRingCat g.base).map η' ≫ eComp)
  have hβ : β ≫ (TopCat.Sheaf.pushforward CommRingCat φ.base).map α' = α ≫ φc := by
    apply (adjπ.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
      Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    change (g.c.app V ≫ η'.hom.app (op ((Opens.map g.base).obj V.unop)) ≫
        eqToHom (congrArg (fun W => F.obj.obj (op W)) (hpre V.unop))) ≫
        α'.hom.app (op ((Opens.map φ.base).obj ((Opens.map π.base).obj V.unop))) =
      π.c.app V ≫ φ.c.app (op ((Opens.map π.base).obj V.unop))
    have hα' : η' ≫ (TopCat.Sheaf.pushforward CommRingCat π'.base).map α' =
        (⟨π'.c⟩ : M'.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat π'.base).obj U'.sheaf) := by
      change adjπ'.homEquiv M'.sheaf U'.sheaf α' = ⟨π'.c⟩
      exact Equiv.apply_symm_apply _ _
    have hα'V : η'.hom.app (op ((Opens.map g.base).obj V.unop)) ≫
        α'.hom.app (op ((Opens.map π'.base).obj ((Opens.map g.base).obj V.unop))) =
        π'.c.app (op ((Opens.map g.base).obj V.unop)) :=
      congrArg (fun k => k.hom.app (op ((Opens.map g.base).obj V.unop))) hα'
    have hnat : eqToHom (congrArg (fun W => F.obj.obj (op W)) (hpre V.unop)) ≫
        α'.hom.app (op ((Opens.map φ.base).obj ((Opens.map π.base).obj V.unop))) =
        α'.hom.app (op ((Opens.map π'.base).obj ((Opens.map g.base).obj V.unop))) ≫
          eqToHom (congrArg (fun W => U'.sheaf.obj.obj (op W)) (hpre V.unop)) := by
      have := α'.hom.naturality (eqToHom (hpre V.unop).symm).op
      simpa [eqToHom_map] using this
    rw [Category.assoc, Category.assoc]
    erw [hnat]
    have hstep : η'.hom.app (op ((Opens.map g.base).obj V.unop)) ≫
        (α'.hom.app (op ((Opens.map π'.base).obj ((Opens.map g.base).obj V.unop))) ≫
          eqToHom (congrArg (fun W => U'.sheaf.obj.obj (op W)) (hpre V.unop))) =
        π'.c.app (op ((Opens.map g.base).obj V.unop)) ≫
          eqToHom (congrArg (fun W => U'.sheaf.obj.obj (op W)) (hpre V.unop)) := by
      erw [← Category.assoc, hα'V]
    erw [hstep]
    have h1 : ∀ {k₁ k₂ : U' ⟶ M} (hk : k₁ = k₂),
        k₂.c.app V ≫ eqToHom (by rw [hk]) = k₁.c.app V := by
      intro k₁ k₂ hk
      subst hk
      simp
    rw [← Category.assoc]
    exact h1 hπ
  let D : PresheafOfModulesOfCommRing.Derivation' (R := U.sheaf.obj) pushΩ'.val α.hom :=
    { d := fun {V} => d'.d.comp (φ.c.app V).hom.toAddMonoidHom
      d_mul := fun {V} a b => by
        change d'.d (φ.c.app V (a * b)) = _
        rw [map_mul, d'.d_mul]
        rfl
      d_map := fun {V W} r a => by
        change d'.d (φ.c.app W (U.presheaf.map r a)) = _
        have hnat : φ.c.app W (U.presheaf.map r a) =
            U'.sheaf.obj.map ((Opens.map φ.base).map r.unop).op (φ.c.app V a) :=
          congrArg (fun k => k a) (φ.c.naturality r)
        rw [hnat, d'.d_map]
        rfl
      d_app := fun {V} a => by
        change d'.d (φ.c.app V (α.hom.app V a)) = 0
        have h : α'.hom.app (op ((Opens.map φ.base).obj V.unop)) (β.hom.app V a) =
            φ.c.app V (α.hom.app V a) :=
          congrArg (fun t => t.hom.app V a) hβ
        rw [← h]
        exact d'.d_app (β.hom.app V a) }
  let ψPre := (PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' α.hom).desc D
  let ψSh : Ω ⟶ pushΩ' :=
    ((PresheafOfModules.sheafificationAdjunction (𝟙 U.ringCatSheaf.obj)).homEquiv _ pushΩ').symm ψPre
  let κ : (Scheme.Modules.pullback φ).obj Ω ⟶ Ω' :=
    (Scheme.Modules.pullback φ).map (gwToRelativeDifferentials π) ≫
      _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap φ π π' g hπ ≫
        ofRelativeDifferentials π'
  let dφ : (Scheme.Modules.pullback φ).obj Ω ⟶ Ω' :=
    ((Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv Ω Ω').symm ψSh
  have hΩ : gwMarkedSectionCotangentLine π σ = (Scheme.Modules.pullback σ).obj Ω :=
    gwMarkedSectionCotangentLine_eq π σ
  have hΩ' : gwMarkedSectionCotangentLine π' σ' = (Scheme.Modules.pullback σ').obj Ω' :=
    gwMarkedSectionCotangentLine_eq π' σ'
  rw [schemeSectionCotangentPullback_expand]
  change IsIso ((Scheme.Modules.pullback f).map (eqToHom hΩ) ≫
      (Scheme.Modules.pullbackComp f σ).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr hσ.symm).hom.app Ω ≫
          (Scheme.Modules.pullbackComp σ' φ).inv.app Ω ≫
            (Scheme.Modules.pullback σ').map dφ ≫ eqToHom hΩ'.symm)
  -- `dφ` is the base-change isomorphism for relative differentials transported through the
  -- canonical isomorphism of the two presentations of the relative differentials.
  have hdφ : (Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv Ω Ω' dφ = ψSh := by
    rw [show dφ =
        ((Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv Ω Ω').symm ψSh from rfl]
    exact Equiv.apply_symm_apply _ _
  let P := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
    (Stacks.AlgebraicGeometry.inverseImageStructureMap π).hom
  have hgw : gwUniversalDerivation π =
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
        (Stacks.AlgebraicGeometry.inverseImageStructureMap π).hom).postcomp
        ((PresheafOfModules.sheafificationAdjunction (𝟙 U.ringCatSheaf.obj)).unit.app P) := rfl
  -- `ψSh` carries the sheafified universal derivation of `π` to `D`.
  have hDψ : (gwUniversalDerivation π).postcomp ψSh.val = D := by
    rw [hgw]
    change (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
        (Stacks.AlgebraicGeometry.inverseImageStructureMap π).hom).postcomp
      ((PresheafOfModules.sheafificationAdjunction (𝟙 U.ringCatSheaf.obj)).unit.app P ≫ ψSh.val) = D
    have hmap : (PresheafOfModules.sheafificationAdjunction (𝟙 U.ringCatSheaf.obj)).unit.app P ≫ ψSh.val = ψPre := by
      change (PresheafOfModules.sheafificationAdjunction (𝟙 U.ringCatSheaf.obj)).homEquiv P pushΩ' ψSh = ψPre
      exact Equiv.apply_symm_apply _ _
    rw [hmap]
    exact (PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' α.hom).fac D
  let η_A := (Scheme.Modules.pullbackPushforwardAdjunction φ).unit.app Ω
  let η_B := (Scheme.Modules.pullbackPushforwardAdjunction φ).unit.app
    (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials π)
  have hnat : η_A ≫ (Scheme.Modules.pushforward φ).map
      ((Scheme.Modules.pullback φ).map (gwToRelativeDifferentials π)) =
      gwToRelativeDifferentials π ≫ η_B :=
    Adjunction.unit_naturality _ _
  have hkk : (Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv Ω Ω' κ =
      η_A ≫ (Scheme.Modules.pushforward φ).map κ := rfl
  have h1 : (Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv Ω Ω' κ =
      gwToRelativeDifferentials π ≫
        (η_B ≫ (Scheme.Modules.pushforward φ).map
          (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap φ π π' g hπ) ≫
            (Scheme.Modules.pushforward φ).map (ofRelativeDifferentials π')) := by
    rw [hkk]
    show η_A ≫ (Scheme.Modules.pushforward φ).map
        ((Scheme.Modules.pullback φ).map (gwToRelativeDifferentials π) ≫
          _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap φ π π' g hπ ≫
            ofRelativeDifferentials π') = _
    simp only [Functor.map_comp]
    rw [← Category.assoc, hnat, Category.assoc]
  -- `κ` transposes to the same pushed-forward sheaf map.
  have hDκ : (gwUniversalDerivation π).postcomp
      ((Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv Ω Ω' κ).val = D := by
    have hofr : ∀ (X : U'.Opens) (y : U'.sheaf.obj.obj (.op X)),
        ((ofRelativeDifferentials π').val.app (.op X)).hom
            ((_root_.Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation π').d y) =
          (gwUniversalDerivation π').d y := by
      intro X y
      have h := congrArg (fun d => d.d y)
        (universalRelativeDerivation_postcomp_ofRelativeDifferentials π')
      exact h
    ext V x
    cases V with
    | op U =>
    rw [h1, gwUniversalDerivation_postcomp_comp π (gwToRelativeDifferentials π)
        (η_B ≫ (Scheme.Modules.pushforward φ).map
          (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap φ π π' g hπ) ≫
            (Scheme.Modules.pushforward φ).map (ofRelativeDifferentials π')),
      gwUniversalDerivation_postcomp_gwToRelativeDifferentials π]
    change ((η_B ≫ (Scheme.Modules.pushforward φ).map
          (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap φ π π' g hπ) ≫
            (Scheme.Modules.pushforward φ).map (ofRelativeDifferentials π')).app U)
        ((_root_.Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation π).d x) =
      d'.d ((φ.app U).hom x)
    rw [AlgebraicGeometry.Scheme.Modules.Hom.comp_app, AlgebraicGeometry.Scheme.Modules.Hom.comp_app,
      AlgebraicGeometry.Scheme.Modules.pushforward_map_app,
      AlgebraicGeometry.Scheme.Modules.pushforward_map_app]
    change (ofRelativeDifferentials π').app (φ ⁻¹ᵁ U)
          ((_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap φ π π' g hπ).app
            (φ ⁻¹ᵁ U)
            (η_B.app U
              ((_root_.Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation π).d x))) =
      d'.d ((φ.app U).hom x)
    rw [show (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap φ π π' g hπ).app (φ ⁻¹ᵁ U)
          (η_B.app U ((_root_.Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation π).d x)) =
        (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation π').d
          ((φ.app U).hom x) from
        _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap_app_d g hπ U x]
    rw [show (ofRelativeDifferentials π').app (φ ⁻¹ᵁ U)
          ((_root_.Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation π').d
            ((φ.app U).hom x)) =
        (gwUniversalDerivation π').d ((φ.app U).hom x) from hofr _ _]
  have hκ : dφ = κ := by
    have hψ : ψSh = (Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv Ω Ω' κ := by
      apply eq_of_postcomp_eq_gwUniversalDerivation π
      rw [hDψ, hDκ]
    rw [show dφ =
        ((Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv Ω Ω').symm ψSh from rfl,
      hψ, Equiv.symm_apply_apply]
  rw [hκ]
  -- Every factor is an isomorphism: the two marked-section lines are identified with the
  -- presentations, the pullback functor preserves isomorphisms and the base-change map
  -- is one by Tag 01V0.
  haveI hisogw : IsIso (gwToRelativeDifferentials π) := by
    have h := (gwCotangentΩIsoRelativeDifferentials π).hom_inv_id
    have e : (gwCotangentΩIsoRelativeDifferentials π).hom = gwToRelativeDifferentials π := rfl
    rw [e] at h
    exact ⟨⟨ofRelativeDifferentials π, h, by
      have h' := (gwCotangentΩIsoRelativeDifferentials π).inv_hom_id
      have e' : (gwCotangentΩIsoRelativeDifferentials π).inv = ofRelativeDifferentials π := rfl
      rw [e'] at h'
      exact h'⟩⟩

  haveI hisoofr : IsIso (ofRelativeDifferentials π') := by
    have h := (gwCotangentΩIsoRelativeDifferentials π').inv_hom_id
    have e' : (gwCotangentΩIsoRelativeDifferentials π').inv = ofRelativeDifferentials π' := rfl
    have e'' : (gwCotangentΩIsoRelativeDifferentials π').hom = gwToRelativeDifferentials π' := rfl
    rw [e', e''] at h
    exact ⟨⟨gwToRelativeDifferentials π', h, by
      have h2 := (gwCotangentΩIsoRelativeDifferentials π').hom_inv_id
      rw [e', e''] at h2
      exact h2⟩⟩

  haveI hisoreldiff : IsIso
      (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap φ π π' g hπ) :=
    _root_.Stacks.AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_of_isPullback φ π' π g hcart
  haveI hisoκ : IsIso κ := by
    show IsIso ((Scheme.Modules.pullback φ).map (gwToRelativeDifferentials π) ≫
        _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap φ π π' g hπ ≫
          ofRelativeDifferentials π')
    infer_instance
  haveI h3 : IsIso (eqToHom hΩ) := by
    refine ⟨⟨eqToHom hΩ.symm, ?_, ?_⟩⟩ <;> simp

  haveI h4 : IsIso (eqToHom hΩ'.symm) := by
    refine ⟨⟨eqToHom hΩ', ?_, ?_⟩⟩ <;> simp

  infer_instance


/-- The marked-section cotangent line is the pullback of the sheafified relative differentials,
expressed with the named object `gwCotangentΩ`. -/
theorem gwMarkedSectionCotangentLine_eq_pullback
    {S U M : Scheme.{u}} (π : U ⟶ M) (σ : S ⟶ U) :
    gwMarkedSectionCotangentLine π σ =
      (Scheme.Modules.pullback σ).obj (gwCotangentΩ π) := by
  rw [gwMarkedSectionCotangentLine_eq]
  rfl

/-- The canonical pullback morphism of marked-section cotangent lines, rewritten through the
canonical bridge to the corepresenting sheaf of relative differentials: it is the pullback of
`relativeDifferentialsMap`, transported through the canonical identification
`gwMarkedSectionCotangentLine_eq` and the composition and congruence isomorphisms of module
pullbacks. -/
theorem schemeSectionCotangentPullback_eq_relativeDifferentials
    {S U M S' U' M' : Scheme.{u}}
    (π : U ⟶ M) (σ : S ⟶ U) (π' : U' ⟶ M') (σ' : S' ⟶ U')
    (f : S' ⟶ S) (φ : U' ⟶ U) (g : M' ⟶ M)
    (hπ : φ ≫ π = π' ≫ g) (hσ : σ' ≫ φ = f ≫ σ) :
    schemeSectionCotangentPullback π σ π' σ' f φ g hπ hσ =
      (Scheme.Modules.pullback f).map (eqToHom (gwMarkedSectionCotangentLine_eq_pullback π σ)) ≫
        (Scheme.Modules.pullbackComp f σ).hom.app (gwCotangentΩ π) ≫
        (Scheme.Modules.pullbackCongr hσ.symm).hom.app (gwCotangentΩ π) ≫
        (Scheme.Modules.pullbackComp σ' φ).inv.app (gwCotangentΩ π) ≫
        (Scheme.Modules.pullback σ').map
          ((Scheme.Modules.pullback φ).map (gwToRelativeDifferentials π) ≫
            _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap φ π π' g hπ ≫
              ofRelativeDifferentials π') ≫
        eqToHom (gwMarkedSectionCotangentLine_eq_pullback π' σ').symm := by
  classical
  let α : (TopCat.Sheaf.pullback CommRingCat π.base).obj M.sheaf ⟶ U.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat π.base).homEquiv
      M.sheaf U.sheaf).symm ⟨π.c⟩
  let α' : (TopCat.Sheaf.pullback CommRingCat π'.base).obj M'.sheaf ⟶ U'.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat π'.base).homEquiv
      M'.sheaf U'.sheaf).symm ⟨π'.c⟩
  let Ω : U.Modules := gwCotangentΩ π
  let Ω' : U'.Modules := gwCotangentΩ π'
  let d' : PresheafOfModulesOfCommRing.Derivation' (R := U'.sheaf.obj) Ω'.val α'.hom :=
    gwUniversalDerivation π'
  let pushΩ' : U.Modules := (Scheme.Modules.pushforward φ).obj Ω'
  let adjπ := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat π.base
  let adjπ' := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat π'.base
  let F := (TopCat.Sheaf.pullback CommRingCat π'.base).obj M'.sheaf
  let η' : M'.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat π'.base).obj F :=
    adjπ'.unit.app M'.sheaf
  have hpre : ∀ V : M.Opens,
      (Opens.map π'.base).obj ((Opens.map g.base).obj V) =
        (Opens.map φ.base).obj ((Opens.map π.base).obj V) := by
    intro V
    change (Opens.map (π' ≫ g).base).obj V = (Opens.map (φ ≫ π).base).obj V
    rw [hπ]
  let eComp : (TopCat.Sheaf.pushforward CommRingCat g.base).obj
      ((TopCat.Sheaf.pushforward CommRingCat π'.base).obj F) ⟶
      (TopCat.Sheaf.pushforward CommRingCat π.base).obj
        ((TopCat.Sheaf.pushforward CommRingCat φ.base).obj F) :=
    { hom :=
        { app := fun V => eqToHom (congrArg (fun W => F.obj.obj (op W)) (hpre V.unop))
          naturality := fun V W r => by
            change F.obj.map ((Opens.map π'.base).map ((Opens.map g.base).map r.unop)).op ≫
                eqToHom (congrArg (fun W => F.obj.obj (op W)) (hpre W.unop)) =
              eqToHom (congrArg (fun W => F.obj.obj (op W)) (hpre V.unop)) ≫
                F.obj.map ((Opens.map φ.base).map ((Opens.map π.base).map r.unop)).op
            have hr : (Opens.map φ.base).map ((Opens.map π.base).map r.unop) ≫
                eqToHom (hpre V.unop).symm =
                eqToHom (hpre W.unop).symm ≫
                  (Opens.map π'.base).map ((Opens.map g.base).map r.unop) := by
              apply Subsingleton.elim
            have hrop := congrArg (fun k => F.obj.map k.op) hr
            simpa [Functor.map_comp, eqToHom_map] using hrop.symm } }
  let gc : M.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat g.base).obj M'.sheaf := ⟨g.c⟩
  let φc : U.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat φ.base).obj U'.sheaf := ⟨φ.c⟩
  let β : (TopCat.Sheaf.pullback CommRingCat π.base).obj M.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat φ.base).obj F :=
    (adjπ.homEquiv _ _).symm
      (gc ≫ (TopCat.Sheaf.pushforward CommRingCat g.base).map η' ≫ eComp)
  have hβ : β ≫ (TopCat.Sheaf.pushforward CommRingCat φ.base).map α' = α ≫ φc := by
    apply (adjπ.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
      Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    change (g.c.app V ≫ η'.hom.app (op ((Opens.map g.base).obj V.unop)) ≫
        eqToHom (congrArg (fun W => F.obj.obj (op W)) (hpre V.unop))) ≫
        α'.hom.app (op ((Opens.map φ.base).obj ((Opens.map π.base).obj V.unop))) =
      π.c.app V ≫ φ.c.app (op ((Opens.map π.base).obj V.unop))
    have hα' : η' ≫ (TopCat.Sheaf.pushforward CommRingCat π'.base).map α' =
        (⟨π'.c⟩ : M'.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat π'.base).obj U'.sheaf) := by
      change adjπ'.homEquiv M'.sheaf U'.sheaf α' = ⟨π'.c⟩
      exact Equiv.apply_symm_apply _ _
    have hα'V : η'.hom.app (op ((Opens.map g.base).obj V.unop)) ≫
        α'.hom.app (op ((Opens.map π'.base).obj ((Opens.map g.base).obj V.unop))) =
        π'.c.app (op ((Opens.map g.base).obj V.unop)) :=
      congrArg (fun k => k.hom.app (op ((Opens.map g.base).obj V.unop))) hα'
    have hnat : eqToHom (congrArg (fun W => F.obj.obj (op W)) (hpre V.unop)) ≫
        α'.hom.app (op ((Opens.map φ.base).obj ((Opens.map π.base).obj V.unop))) =
        α'.hom.app (op ((Opens.map π'.base).obj ((Opens.map g.base).obj V.unop))) ≫
          eqToHom (congrArg (fun W => U'.sheaf.obj.obj (op W)) (hpre V.unop)) := by
      have := α'.hom.naturality (eqToHom (hpre V.unop).symm).op
      simpa [eqToHom_map] using this
    rw [Category.assoc, Category.assoc]
    erw [hnat]
    have hstep : η'.hom.app (op ((Opens.map g.base).obj V.unop)) ≫
        (α'.hom.app (op ((Opens.map π'.base).obj ((Opens.map g.base).obj V.unop))) ≫
          eqToHom (congrArg (fun W => U'.sheaf.obj.obj (op W)) (hpre V.unop))) =
        π'.c.app (op ((Opens.map g.base).obj V.unop)) ≫
          eqToHom (congrArg (fun W => U'.sheaf.obj.obj (op W)) (hpre V.unop)) := by
      erw [← Category.assoc, hα'V]
    erw [hstep]
    have h1 : ∀ {k₁ k₂ : U' ⟶ M} (hk : k₁ = k₂),
        k₂.c.app V ≫ eqToHom (by rw [hk]) = k₁.c.app V := by
      intro k₁ k₂ hk
      subst hk
      simp
    rw [← Category.assoc]
    exact h1 hπ
  let D : PresheafOfModulesOfCommRing.Derivation' (R := U.sheaf.obj) pushΩ'.val α.hom :=
    { d := fun {V} => d'.d.comp (φ.c.app V).hom.toAddMonoidHom
      d_mul := fun {V} a b => by
        change d'.d (φ.c.app V (a * b)) = _
        rw [map_mul, d'.d_mul]
        rfl
      d_map := fun {V W} r a => by
        change d'.d (φ.c.app W (U.presheaf.map r a)) = _
        have hnat : φ.c.app W (U.presheaf.map r a) =
            U'.sheaf.obj.map ((Opens.map φ.base).map r.unop).op (φ.c.app V a) :=
          congrArg (fun k => k a) (φ.c.naturality r)
        rw [hnat, d'.d_map]
        rfl
      d_app := fun {V} a => by
        change d'.d (φ.c.app V (α.hom.app V a)) = 0
        have h : α'.hom.app (op ((Opens.map φ.base).obj V.unop)) (β.hom.app V a) =
            φ.c.app V (α.hom.app V a) :=
          congrArg (fun t => t.hom.app V a) hβ
        rw [← h]
        exact d'.d_app (β.hom.app V a) }
  let ψPre := (PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' α.hom).desc D
  let ψSh : Ω ⟶ pushΩ' :=
    ((PresheafOfModules.sheafificationAdjunction (𝟙 U.ringCatSheaf.obj)).homEquiv _ pushΩ').symm ψPre
  let κ : (Scheme.Modules.pullback φ).obj Ω ⟶ Ω' :=
    (Scheme.Modules.pullback φ).map (gwToRelativeDifferentials π) ≫
      _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap φ π π' g hπ ≫
        ofRelativeDifferentials π'
  let dφ : (Scheme.Modules.pullback φ).obj Ω ⟶ Ω' :=
    ((Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv Ω Ω').symm ψSh
  have hΩ : gwMarkedSectionCotangentLine π σ = (Scheme.Modules.pullback σ).obj Ω :=
    gwMarkedSectionCotangentLine_eq_pullback π σ
  have hΩ' : gwMarkedSectionCotangentLine π' σ' = (Scheme.Modules.pullback σ').obj Ω' :=
    gwMarkedSectionCotangentLine_eq_pullback π' σ'
  -- `ψSh` carries the sheafified universal derivation of `π` to `D`.
  let P := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
    (Stacks.AlgebraicGeometry.inverseImageStructureMap π).hom
  have hgw : gwUniversalDerivation π =
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
        (Stacks.AlgebraicGeometry.inverseImageStructureMap π).hom).postcomp
        ((PresheafOfModules.sheafificationAdjunction (𝟙 U.ringCatSheaf.obj)).unit.app P) := rfl
  have hDψ : (gwUniversalDerivation π).postcomp ψSh.val = D := by
    rw [hgw]
    change (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
        (Stacks.AlgebraicGeometry.inverseImageStructureMap π).hom).postcomp
      ((PresheafOfModules.sheafificationAdjunction (𝟙 U.ringCatSheaf.obj)).unit.app P ≫ ψSh.val) = D
    have hmap : (PresheafOfModules.sheafificationAdjunction (𝟙 U.ringCatSheaf.obj)).unit.app P ≫ ψSh.val = ψPre := by
      change (PresheafOfModules.sheafificationAdjunction (𝟙 U.ringCatSheaf.obj)).homEquiv P pushΩ' ψSh = ψPre
      exact Equiv.apply_symm_apply _ _
    rw [hmap]
    exact (PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' α.hom).fac D
  let η_A := (Scheme.Modules.pullbackPushforwardAdjunction φ).unit.app Ω
  let η_B := (Scheme.Modules.pullbackPushforwardAdjunction φ).unit.app
    (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials π)
  have hnat : η_A ≫ (Scheme.Modules.pushforward φ).map
      ((Scheme.Modules.pullback φ).map (gwToRelativeDifferentials π)) =
      gwToRelativeDifferentials π ≫ η_B :=
    Adjunction.unit_naturality _ _
  have hkk : (Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv Ω Ω' κ =
      η_A ≫ (Scheme.Modules.pushforward φ).map κ := rfl
  have h1 : (Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv Ω Ω' κ =
      gwToRelativeDifferentials π ≫
        (η_B ≫ (Scheme.Modules.pushforward φ).map
          (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap φ π π' g hπ) ≫
            (Scheme.Modules.pushforward φ).map (ofRelativeDifferentials π')) := by
    rw [hkk]
    show η_A ≫ (Scheme.Modules.pushforward φ).map
        ((Scheme.Modules.pullback φ).map (gwToRelativeDifferentials π) ≫
          _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap φ π π' g hπ ≫
            ofRelativeDifferentials π') = _
    simp only [Functor.map_comp]
    rw [← Category.assoc, hnat, Category.assoc]
  -- `κ` transposes to the same pushed-forward sheaf map.
  have hDκ : (gwUniversalDerivation π).postcomp
      ((Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv Ω Ω' κ).val = D := by
    have hofr : ∀ (X : U'.Opens) (y : U'.sheaf.obj.obj (.op X)),
        ((ofRelativeDifferentials π').val.app (.op X)).hom
            ((_root_.Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation π').d y) =
          (gwUniversalDerivation π').d y := by
      intro X y
      have h := congrArg (fun d => d.d y)
        (universalRelativeDerivation_postcomp_ofRelativeDifferentials π')
      exact h
    ext V x
    cases V with
    | op U =>
    rw [h1, gwUniversalDerivation_postcomp_comp π (gwToRelativeDifferentials π)
        (η_B ≫ (Scheme.Modules.pushforward φ).map
          (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap φ π π' g hπ) ≫
            (Scheme.Modules.pushforward φ).map (ofRelativeDifferentials π')),
      gwUniversalDerivation_postcomp_gwToRelativeDifferentials π]
    change ((η_B ≫ (Scheme.Modules.pushforward φ).map
          (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap φ π π' g hπ) ≫
            (Scheme.Modules.pushforward φ).map (ofRelativeDifferentials π')).app U)
        ((_root_.Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation π).d x) =
      d'.d ((φ.app U).hom x)
    rw [AlgebraicGeometry.Scheme.Modules.Hom.comp_app, AlgebraicGeometry.Scheme.Modules.Hom.comp_app,
      AlgebraicGeometry.Scheme.Modules.pushforward_map_app,
      AlgebraicGeometry.Scheme.Modules.pushforward_map_app]
    change (ofRelativeDifferentials π').app (φ ⁻¹ᵁ U)
          ((_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap φ π π' g hπ).app
            (φ ⁻¹ᵁ U)
            (η_B.app U
              ((_root_.Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation π).d x))) =
      d'.d ((φ.app U).hom x)
    rw [show (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap φ π π' g hπ).app (φ ⁻¹ᵁ U)
          (η_B.app U ((_root_.Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation π).d x)) =
        (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation π').d
          ((φ.app U).hom x) from
        _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap_app_d g hπ U x]
    rw [show (ofRelativeDifferentials π').app (φ ⁻¹ᵁ U)
          ((_root_.Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation π').d
            ((φ.app U).hom x)) =
        (gwUniversalDerivation π').d ((φ.app U).hom x) from hofr _ _]
  have hκ : dφ = κ := by
    have hψ : ψSh = (Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv Ω Ω' κ := by
      apply eq_of_postcomp_eq_gwUniversalDerivation π
      rw [hDψ, hDκ]
    rw [show dφ =
        ((Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv Ω Ω').symm ψSh from rfl,
      hψ, Equiv.symm_apply_apply]
  rw [schemeSectionCotangentPullback_expand]
  change (Scheme.Modules.pullback f).map (eqToHom hΩ) ≫
      (Scheme.Modules.pullbackComp f σ).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr hσ.symm).hom.app Ω ≫
          (Scheme.Modules.pullbackComp σ' φ).inv.app Ω ≫
            (Scheme.Modules.pullback σ').map dφ ≫ eqToHom hΩ'.symm =
    (Scheme.Modules.pullback f).map (eqToHom (gwMarkedSectionCotangentLine_eq_pullback π σ)) ≫
        (Scheme.Modules.pullbackComp f σ).hom.app (gwCotangentΩ π) ≫
        (Scheme.Modules.pullbackCongr hσ.symm).hom.app (gwCotangentΩ π) ≫
        (Scheme.Modules.pullbackComp σ' φ).inv.app (gwCotangentΩ π) ≫
        (Scheme.Modules.pullback σ').map
          ((Scheme.Modules.pullback φ).map (gwToRelativeDifferentials π) ≫
            _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap φ π π' g hπ ≫
              ofRelativeDifferentials π') ≫
        eqToHom (gwMarkedSectionCotangentLine_eq_pullback π' σ').symm
  rw [hκ]


/-- Pulling back a marked-section cotangent line along the identity square is the pullback unitor. -/
theorem schemeSectionCotangentPullback_id
    {S U M : Scheme.{u}} (π : U ⟶ M) (σ : S ⟶ U)
    (hπ : 𝟙 U ≫ π = π ≫ 𝟙 M) (hσ : σ ≫ 𝟙 U = 𝟙 S ≫ σ) :
    schemeSectionCotangentPullback π σ π σ (𝟙 S) (𝟙 U) (𝟙 M) hπ hσ =
      (Scheme.Modules.pullbackId S).hom.app (gwMarkedSectionCotangentLine π σ) := by
  classical
  rw [schemeSectionCotangentPullback_eq_relativeDifferentials]
  have hrel : _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap
      (𝟙 U) π π (𝟙 M) hπ =
      (Scheme.Modules.pullbackId U).hom.app
        (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials π) := by
    simpa using (_root_.Stacks.AlgebraicGeometry.relativeDifferentialsMap_id_overBase
      (T := Over.mk π))
  have hgw : gwToRelativeDifferentials π ≫ ofRelativeDifferentials π = 𝟙 (gwCotangentΩ π) :=
    (gwCotangentΩIsoRelativeDifferentials π).hom_inv_id
  have hnat := (Scheme.Modules.pullbackId U).hom.naturality (gwToRelativeDifferentials π)
  have hκ : (Scheme.Modules.pullback (𝟙 U)).map (gwToRelativeDifferentials π) ≫
      _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap (𝟙 U) π π (𝟙 M) hπ ≫
        ofRelativeDifferentials π = (Scheme.Modules.pullbackId U).hom.app (gwCotangentΩ π) := by
    rw [hrel, ← Category.assoc, hnat]
    change (Scheme.Modules.pullbackId U).hom.app (gwCotangentΩ π) ≫
      gwToRelativeDifferentials π ≫ ofRelativeDifferentials π = _
    rw [hgw]
    exact Category.comp_id _
  rw [hκ]
  have e1 : (Scheme.Modules.pullback (𝟙 S ≫ σ)).obj (gwCotangentΩ π) =
      (Scheme.Modules.pullback σ).obj (gwCotangentΩ π) := by simp
  have hleft := Scheme.Modules.pseudofunctor_left_unitality_app σ (gwCotangentΩ π)
  have hright := Scheme.Modules.pseudofunctor_right_unitality_app σ (gwCotangentΩ π)
  have hright' : (Scheme.Modules.pullbackComp (𝟙 S) σ).hom.app (gwCotangentΩ π) =
      (Scheme.Modules.pullbackId S).hom.app
          ((Scheme.Modules.pullback σ).obj (gwCotangentΩ π)) ≫
        eqToHom e1.symm := by
    have h1 : (Scheme.Modules.pullbackComp (𝟙 S) σ).hom.app (gwCotangentΩ π) ≫
        eqToHom e1 =
        (Scheme.Modules.pullbackId S).hom.app
          ((Scheme.Modules.pullback σ).obj (gwCotangentΩ π)) := by
      have h2 := congrArg (fun k =>
        (Scheme.Modules.pullbackComp (𝟙 S) σ).hom.app (gwCotangentΩ π) ≫ k) hright
      simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp] at h2
      exact h2.symm
    calc
      (Scheme.Modules.pullbackComp (𝟙 S) σ).hom.app (gwCotangentΩ π)
          = ((Scheme.Modules.pullbackComp (𝟙 S) σ).hom.app (gwCotangentΩ π) ≫
              eqToHom e1) ≫ eqToHom e1.symm := by
                rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      _ = (Scheme.Modules.pullbackId S).hom.app
            ((Scheme.Modules.pullback σ).obj (gwCotangentΩ π)) ≫
            eqToHom e1.symm := by rw [h1]
  rw [hright']
  -- the middle pullback-congruence and equality transports cancel
  have hσ' : hσ.symm = (Category.id_comp σ).trans (Category.comp_id σ).symm :=
    Subsingleton.elim _ _
  rw [hσ']
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id,
    Category.assoc]
  -- rewrite the left-unitality factor
  have hsuffix : (Scheme.Modules.pullbackComp σ (𝟙 U)).inv.app (gwCotangentΩ π) ≫
      ((Scheme.Modules.pullback σ).map ((Scheme.Modules.pullbackId U).hom.app (gwCotangentΩ π)) ≫
        eqToHom (gwMarkedSectionCotangentLine_eq_pullback π σ).symm) =
      eqToHom (by simp) ≫ eqToHom (gwMarkedSectionCotangentLine_eq_pullback π σ).symm := by
    rw [← Category.assoc, hleft]
  rw [hsuffix]
  simp only [eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id, Category.assoc]
  -- naturality of `pullbackId` and cancellation of the marked-line comparisons
  rw [← Category.assoc]
  rw [(Scheme.Modules.pullbackId S).hom.naturality
    (eqToHom (gwMarkedSectionCotangentLine_eq_pullback π σ))]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id, Functor.id_map]


end HodgeAtoms.Stack
