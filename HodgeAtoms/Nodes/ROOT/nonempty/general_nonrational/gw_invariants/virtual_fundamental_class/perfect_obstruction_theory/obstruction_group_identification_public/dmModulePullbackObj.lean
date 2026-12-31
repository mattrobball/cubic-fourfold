module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => TauCeti.SheafOfModules.ringCatSheaf (Ret[X])
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

universe u

/-- Ordinary module pullback along a morphism of Deligne–Mumford stacks on their small étale sites. -/
def dmModulePullbackObj {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (u : StackInGroupoids.Hom Y X) (M : DifferentialStackModules X) :
    DifferentialStackModules Y :=
  (modulePullback (Ret[X]) (Ret[Y]) (inducedEtaleRingedToposMorphism u hX hY)).obj M

/-- Derived `Ext^i_{O_T}(Lg^* E, J) = Hom_{D(O_T)}(Lg^* E, J[i])` on a Deligne–Mumford stack `T`. -/
def dmExtGroup {M T : StackInGroupoids.{u}}
    (hM : IsDeligneMumford M) (hT : IsDeligneMumford T)
    (g : StackInGroupoids.Hom T M) (E : Der[M])
    (J : DifferentialStackModules T) (i : ℤ) : Type (u + 1) :=
  (dmStackDerivedPullback g hM hT).obj E ⟶
    (DerivedCategory.singleFunctor (DifferentialStackModules T) (-i)).obj J

instance instAddCommGroupDmExtGroup {M T : StackInGroupoids.{u}}
    (hM : IsDeligneMumford M) (hT : IsDeligneMumford T)
    (g : StackInGroupoids.Hom T M) (E : Der[M])
    (J : DifferentialStackModules T) (i : ℤ) :
    AddCommGroup (dmExtGroup hM hT g E J i) :=
  inferInstanceAs (AddCommGroup ((dmStackDerivedPullback g hM hT).obj E ⟶
    (DerivedCategory.singleFunctor (DifferentialStackModules T) (-i)).obj J))

/-- Cohomology group `H^i(P, f^* A ⊗ π^* J) = Hom_{D(O_P)}(O_P, (f^* A ⊗ π^* J)[i])` on a
Deligne–Mumford stack `P`. -/
def dmCohomGroup {Y T P : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T) (i : ℤ) : Type (u + 1) :=
  𝟙_ Der[P] ⟶
    (DerivedCategory.singleFunctor (DifferentialStackModules P) (-i)).obj
      (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J)

instance instAddCommGroupDmCohomGroup {Y T P : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T) (i : ℤ) :
    AddCommGroup (dmCohomGroup hY hT hP f π A J i) :=
  inferInstanceAs (AddCommGroup (𝟙_ Der[P] ⟶
    (DerivedCategory.singleFunctor (DifferentialStackModules P) (-i)).obj
      (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J)))

/-- Base-change comparison on the tensor coefficient `f^* A ⊗ π^* J` along a morphism `v : P₁ → P`
between Deligne–Mumford stacks equipped with 2-isomorphisms `v ∘ f ≅ f₁` and `v ∘ π ≅ π₁ ∘ u`. -/
def dmPullbackTensorBaseChangeMap {Y T T₁ P P₁ : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T) (hT₁ : IsDeligneMumford T₁)
    (hP : IsDeligneMumford P) (hP₁ : IsDeligneMumford P₁)
    (u : StackInGroupoids.Hom T₁ T)
    (f : StackInGroupoids.Hom P Y) (f₁ : StackInGroupoids.Hom P₁ Y)
    (π : StackInGroupoids.Hom P T) (π₁ : StackInGroupoids.Hom P₁ T₁)
    (v : StackInGroupoids.Hom P₁ P)
    (ef : Cell(P₁, Y; v.vcomp f, f₁)) (eπ : Cell(P₁, T; v.vcomp π, π₁.vcomp u))
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T) :
    (modulePullback (Ret[P]) (Ret[P₁]) (inducedEtaleRingedToposMorphism v hP hP₁)).obj
        (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J) ⟶
      dmModulePullbackObj hY hP₁ f₁ A ⊗
        dmModulePullbackObj hT₁ hP₁ π₁ (dmModulePullbackObj hT hT₁ u J) :=
  let mpComp (X₁ X₂ X₃ : StackInGroupoids.{u})
      (h₁ : IsDeligneMumford X₁) (h₂ : IsDeligneMumford X₂) (h₃ : IsDeligneMumford X₃)
      (a : StackInGroupoids.Hom X₂ X₁) (b : StackInGroupoids.Hom X₃ X₂) :
      modulePullback (Ret[X₁]) (Ret[X₃])
        (inducedEtaleRingedToposMorphism (b.vcomp a) h₁ h₃) ≅
      modulePullback (Ret[X₁]) (Ret[X₂]) (inducedEtaleRingedToposMorphism a h₁ h₂) ⋙
        modulePullback (Ret[X₂]) (Ret[X₃]) (inducedEtaleRingedToposMorphism b h₂ h₃) :=
    (modulePullbackTwoIso.{u + 1})
        (etaleRingedToposCompositionIso a b h₁ h₂ h₃) ≪≫
      (modulePullbackCompIso.{u + 1})
        (inducedEtaleRingedToposMorphism a h₁ h₂)
        (inducedEtaleRingedToposMorphism b h₂ h₃)
  let mpTwo (X₁ X₂ : StackInGroupoids.{u})
      (h₁ : IsDeligneMumford X₁) (h₂ : IsDeligneMumford X₂)
      {a b : StackInGroupoids.Hom X₂ X₁} (α : Cell(X₂, X₁; a, b)) :
      modulePullback (Ret[X₁]) (Ret[X₂]) (inducedEtaleRingedToposMorphism a h₁ h₂) ≅
      modulePullback (Ret[X₁]) (Ret[X₂]) (inducedEtaleRingedToposMorphism b h₁ h₂) :=
    (modulePullbackTwoIso.{u + 1})
      (etaleRingedToposTwoCellIso h₁ h₂ α)
  let φv := inducedEtaleRingedToposMorphism v hP hP₁
  let vOplax := (modulePullbackMonoidal (Ret[P]) (Ret[P₁]) φv).toOplaxMonoidal
  let fA := dmModulePullbackObj hY hP f A
  let πJ := dmModulePullbackObj hT hP π J
  let iso_f := (mpComp Y P P₁ hY hP hP₁ f v).symm.app A ≪≫ (mpTwo Y P₁ hY hP₁ ef).app A
  let iso_π := (mpComp T P P₁ hT hP hP₁ π v).symm.app J ≪≫
    (mpTwo T P₁ hT hP₁ eπ).app J ≪≫
    (mpComp T T₁ P₁ hT hT₁ hP₁ u π₁).app J
  vOplax.δ fA πJ ≫ (iso_f.hom ⊗ₘ iso_π.hom)

/-- Base-change map on derived `Ext^i(Lg^* E, J)` along `u : T₁ → T`. It sends a representative
`x : Lg^* E ⟶ J[i]` to the composite obtained by precomposing with the canonical derived-pullback
composition isomorphism `L(g ∘ u)^* E ≅ Lu^* Lg^* E` (`dmDerivedPullbackCompIso`), applying `Lu`
to `x`, and postcomposing with the single-complex pullback comparison `Lu^*(J[i]) ⟶ (u^* J)[i]`.
In the categorical `vcomp` notation, the composite `g ∘ u` is `u.vcomp g`. -/
def dmExtBaseChangeMap {M T T₁ : StackInGroupoids.{u}}
    (hM : IsDeligneMumford M) (hT : IsDeligneMumford T) (hT₁ : IsDeligneMumford T₁)
    (g : StackInGroupoids.Hom T M) (u : StackInGroupoids.Hom T₁ T)
    (E : Der[M]) (J : DifferentialStackModules T) (i : ℤ)
    (x : dmExtGroup hM hT g E J i) :
    dmExtGroup hM hT₁ (u.vcomp g) E (dmModulePullbackObj hT hT₁ u J) i :=
  let φu := inducedEtaleRingedToposMorphism u hT hT₁
  let Lu := dmStackDerivedPullback u hT hT₁
  let compositionIso := dmDerivedPullbackCompIso g u hM hT hT₁
  let pulledBackClass := Lu.map x
  let coefficientComparison := ringedToposSinglePullbackComparison φu (-i) J
  compositionIso.hom.app E ≫ pulledBackClass ≫ coefficientComparison

/-- Base-change map on cohomology `H^i(P, f^* A ⊗ π^* J)` along a morphism `v : P₁ → P` of
Deligne–Mumford stacks equipped with 2-isomorphisms `v ∘ f ≅ f₁` and `v ∘ π ≅ π₁ ∘ u`. -/
def dmCohomBaseChangeMap {Y T T₁ P P₁ : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T) (hT₁ : IsDeligneMumford T₁)
    (hP : IsDeligneMumford P) (hP₁ : IsDeligneMumford P₁)
    (u : StackInGroupoids.Hom T₁ T)
    (f : StackInGroupoids.Hom P Y) (f₁ : StackInGroupoids.Hom P₁ Y)
    (π : StackInGroupoids.Hom P T) (π₁ : StackInGroupoids.Hom P₁ T₁)
    (v : StackInGroupoids.Hom P₁ P)
    (ef : Cell(P₁, Y; v.vcomp f, f₁)) (eπ : Cell(P₁, T; v.vcomp π, π₁.vcomp u))
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T) (i : ℤ)
    (z : dmCohomGroup hY hT hP f π A J i) :
    dmCohomGroup hY hT₁ hP₁ f₁ π₁ A (dmModulePullbackObj hT hT₁ u J) i :=
  let φv := inducedEtaleRingedToposMorphism v hP hP₁
  let Lv := dmStackDerivedPullback v hP hP₁
  let lvLax := (pullback_symmetric_monoidal (Ret[P]) (Ret[P₁]) φv).toLaxMonoidal
  let coeffIso := dmPullbackTensorBaseChangeMap hY hT hT₁ hP hP₁ u f f₁ π π₁ v ef eπ A J
  lvLax.ε ≫ Lv.map z ≫
    ringedToposSinglePullbackComparison φv (-i)
      (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J) ≫
    (DerivedCategory.singleFunctor (DifferentialStackModules P₁) (-i)).map coeffIso

/-- The family of degreewise identifications for affine tests and quasi-coherent coefficients. -/
structure DmObstructionGroupEquivalences {S : Scheme.{u}} {moduli : StackOver S}
    {U Y' : StackInGroupoids.{u}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y')
    (E : Der[moduli.X]) (A : DifferentialStackModules Y') : Type (u + 2) where
  /-- The obstruction-group equivalence at an affine test, coefficient, and degree. -/
  equivAt :
    let isQcoh (X : Scheme.{u}) (J : DifferentialStackModules (schemeStack X)) : Prop :=
      SheafOfModules.isQuasicoherent (Oet[schemeStack X]) J
    let POf (T : Over S) (g' : StackInGroupoids.Hom (schemeStack T.left) moduli.X) :
        StackInGroupoids.{u} :=
      twoFibreProductStack π g'
    let rOf (T : Over S) (g' : StackInGroupoids.Hom (schemeStack T.left) moduli.X) :
        StackInGroupoids.Hom (POf T g') U :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π g'
    let fOf (T : Over S) (g' : StackInGroupoids.Hom (schemeStack T.left) moduli.X) :
        StackInGroupoids.Hom (POf T g') Y' :=
      (rOf T g').vcomp F
    let πOf (T : Over S) (g' : StackInGroupoids.Hom (schemeStack T.left) moduli.X) :
        StackInGroupoids.Hom (POf T g') (schemeStack T.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π g'
    let hPOf (T : Over S) (g' : StackInGroupoids.Hom (schemeStack T.left) moduli.X) :
        IsDeligneMumford (POf T g') :=
      dmStackFibreProduct_isDeligneMumford π g' hU hM
        (schemeStack_isDeligneMumford T.left)
    ∀ (T : Over S) [IsAffine T.left]
        (g : StackOver.Hom (schemeOverStack T) moduli)
        (J : DifferentialStackModules (schemeStack T.left))
        (_hJ : isQcoh T.left J) (i : ℤ),
        dmExtGroup hM (schemeStack_isDeligneMumford T.left) g.left E J i ≃+
          dmCohomGroup hY (schemeStack_isDeligneMumford T.left) (hPOf T g.left)
            (fOf T g.left) (πOf T g.left) A J i

/-- Existence of one family of obstruction-group identifications satisfying the
coefficient, base-change and amplitude laws, with an optional further compatibility. -/
def dmObstructionGroupIdentificationFamilyWith {S : Scheme.{u}} {moduli : StackOver S}
    {U Y' : StackInGroupoids.{u}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y')
    (E : Der[moduli.X]) (A : DifferentialStackModules Y')
    (extra : Option (DmObstructionGroupEquivalences (moduli := moduli) π F hM hU hY E A → Prop)) : Prop :=
  let isQcoh (X : Scheme.{u}) (J : DifferentialStackModules (schemeStack X)) : Prop :=
    SheafOfModules.isQuasicoherent (Oet[schemeStack X]) J
  let POf (T : Over S) (g' : StackInGroupoids.Hom (schemeStack T.left) moduli.X) :
      StackInGroupoids.{u} :=
    twoFibreProductStack π g'
  let rOf (T : Over S) (g' : StackInGroupoids.Hom (schemeStack T.left) moduli.X) :
      StackInGroupoids.Hom (POf T g') U :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π g'
  let fOf (T : Over S) (g' : StackInGroupoids.Hom (schemeStack T.left) moduli.X) :
      StackInGroupoids.Hom (POf T g') Y' :=
    (rOf T g').vcomp F
  let πOf (T : Over S) (g' : StackInGroupoids.Hom (schemeStack T.left) moduli.X) :
      StackInGroupoids.Hom (POf T g') (schemeStack T.left) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π g'
  let hPOf (T : Over S) (g' : StackInGroupoids.Hom (schemeStack T.left) moduli.X) :
      IsDeligneMumford (POf T g') :=
    dmStackFibreProduct_isDeligneMumford π g' hU hM
      (schemeStack_isDeligneMumford T.left)
  ∃ (e : DmObstructionGroupEquivalences (moduli := moduli) π F hM hU hY E A),
    let laws :=
      -- Naturality in `J`
      (∀ (T : Over S) [IsAffine T.left]
        (g : StackOver.Hom (schemeOverStack T) moduli)
        (J J' : DifferentialStackModules (schemeStack T.left))
        (hJ : isQcoh T.left J) (hJ' : isQcoh T.left J')
        (α : J ⟶ J') (i : ℤ)
        (x : dmExtGroup hM (schemeStack_isDeligneMumford T.left) g.left E J i),
        (e.equivAt T g J' hJ' i).toFun (show dmExtGroup hM (schemeStack_isDeligneMumford T.left) g.left E J' i
            from x ≫ (DerivedCategory.singleFunctor
              (DifferentialStackModules (schemeStack T.left)) (-i)).map α) =
          (show dmCohomGroup hY (schemeStack_isDeligneMumford T.left) (hPOf T g.left)
              (fOf T g.left) (πOf T g.left) A J' i from
            (e.equivAt T g J hJ i).toFun x ≫ (DerivedCategory.singleFunctor
              (DifferentialStackModules (POf T g.left)) (-i)).map
                (𝟙 (dmModulePullbackObj hY (hPOf T g.left) (fOf T g.left) A) ⊗ₘ
                  (modulePullback (Ret[schemeStack T.left]) (Ret[POf T g.left])
                    (inducedEtaleRingedToposMorphism (πOf T g.left)
                      (schemeStack_isDeligneMumford T.left) (hPOf T g.left))).map α))) ∧
      -- Compatibility with base change `T₁ ⟶ T` of affine `S`-schemes
      (∀ (T₁ T : Over S) [IsAffine T₁.left] [IsAffine T.left]
        (u : T₁ ⟶ T) (g : StackOver.Hom (schemeOverStack T) moduli)
        (J : DifferentialStackModules (schemeStack T.left))
        (hJ : isQcoh T.left J) (i : ℤ),
        let T' := schemeStack T.left
        let T₁' := schemeStack T₁.left
        let u' : StackInGroupoids.Hom T₁' T' := schemeStackMap u.left
        let g' : StackInGroupoids.Hom T' moduli.X := g.left
        let g₁' : StackInGroupoids.Hom T₁' moduli.X := u'.vcomp g'
        let g₁ : StackOver.Hom (schemeOverStack T₁) moduli :=
          Over.homMk g₁' (by
              change (u'.vcomp g').vcomp moduli.toBase =
                (schemeStackMap T₁.hom).vcomp
                  (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)
              have h0 : (schemeStackMap T₁.hom).vcomp
                  (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) =
                  schemeStackMap T₁.hom :=
                stackInGroupoidsCategory.comp_id (schemeStackMap T₁.hom)
              have h1 : (u'.vcomp g').vcomp moduli.toBase = u'.vcomp (g'.vcomp moduli.toBase) :=
                stackInGroupoidsCategory.assoc u' g' moduli.toBase
              have h2 : g'.vcomp moduli.toBase = schemeStackMap T.hom := Over.w g
              rw [h0, h1, h2, ← schemeStackMap_comp_eq, Over.w u])
        let hT := schemeStack_isDeligneMumford T.left
        let hT₁ := schemeStack_isDeligneMumford T₁.left
        let uJ : DifferentialStackModules T₁' := dmModulePullbackObj hT hT₁ u' J
        ∃ huJ : isQcoh T₁.left uJ,
          ∀ (v : StackInGroupoids.Hom (POf T₁ g₁') (POf T g'))
            (er : Cell(POf T₁ g₁', U; v.vcomp (rOf T g'), rOf T₁ g₁'))
            (eπ : Cell(POf T₁ g₁', T'; v.vcomp (πOf T g'), (πOf T₁ g₁').vcomp u')),
            Bicategory.whiskerRight (B := SchPseudofunctor.{u}) er.hom π ≫
                (twoFibreProductComm.{u, u + 1} π g₁').hom ≫
                (Pseudofunctor.StrongTrans.associator (πOf T₁ g₁') u' g').inv =
              (Pseudofunctor.StrongTrans.associator v (rOf T g') π).hom ≫
                Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) v
                  (twoFibreProductComm.{u, u + 1} π g').hom ≫
                (Pseudofunctor.StrongTrans.associator v (πOf T g') g').inv ≫
                Bicategory.whiskerRight (B := SchPseudofunctor.{u}) eπ.hom g' →
            let ef : Cell(POf T₁ g₁', Y'; v.vcomp (fOf T g'), fOf T₁ g₁') :=
              (Pseudofunctor.StrongTrans.associator v (rOf T g') F).symm ≪≫
                Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) er F
            ∀ x : dmExtGroup hM hT g' E J i,
              (e.equivAt T₁ g₁ uJ huJ i).toFun (dmExtBaseChangeMap hM hT hT₁ g' u' E J i x) =
                dmCohomBaseChangeMap hY hT hT₁ (hPOf T g') (hPOf T₁ g₁')
                  u' (fOf T g') (fOf T₁ g₁') (πOf T g') (πOf T₁ g₁') v ef eπ A J i
                  ((e.equivAt T g J hJ i).toFun x)) ∧
      -- Vanishing outside degrees 0 and 1
      (∀ (T : Over S) [IsAffine T.left]
        (g : StackOver.Hom (schemeOverStack T) moduli)
        (J : DifferentialStackModules (schemeStack T.left))
        (_hJ : isQcoh T.left J) (i : ℤ),
        (i < 0 ∨ 1 < i) →
        (∀ x : dmExtGroup hM (schemeStack_isDeligneMumford T.left) g.left E J i, x = 0) ∧
        (∀ z : dmCohomGroup hY (schemeStack_isDeligneMumford T.left) (hPOf T g.left)
          (fOf T g.left) (πOf T g.left) A J i, z = 0))
    match extra with
    | none => laws
    | some property => laws ∧ property e





end HodgeAtoms.Stack
