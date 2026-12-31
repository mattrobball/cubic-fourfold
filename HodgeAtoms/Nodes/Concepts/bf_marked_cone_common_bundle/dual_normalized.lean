module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex.eq_comp.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.derived_dual_on_slices
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.dual_natural
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_total_left_pullback_qc_equivalence

public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.dual_sites
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.exact_pullback
public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "FlatJ" F:arg site:arg =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "Mods" R:arg => SheafOfModules.{1} (ringCatSheaf R)
set_option quotPrecheck false in
local notation "Et" F:arg hF:arg st:arg =>
  structureSheafCommRing ((StackOver.ofSlice F hF st).X.toSchPseudofunctor)
set_option quotPrecheck false in
local notation "Fl" site:arg => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

set_option backward.isDefEq.respectTransparency false in
theorem markedDualOnSitesNormalized
    {S : Scheme.{0}}
    (F G : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩))
    (sF : F.IsStack (Scheme.fppfTopology.over S))
    (sG : G.IsStack (Scheme.fppfTopology.over S))
    (A : @StackBigFlatSite S F (fun T => hF (op T)))
    (B : @StackBigFlatSite S G (fun T => hG (op T)))
    [GrothendieckTopology.HasSheafCompose (FlatJ F A) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify (FlatJ F A) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective (FlatJ F A) AddCommGrpCat.{1}]
    [GrothendieckTopology.HasSheafCompose (FlatJ G B) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify (FlatJ G B) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective (FlatJ G B) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (Mods (Et F hF sF))]
    [HasDerivedCategory.{1} (Mods (Et G hG sG))]
    [HasDerivedCategory.{1} (Mods (Fl A))]
    [HasDerivedCategory.{1} (Mods (Fl B))]
    (hX : IsDeligneMumford (StackOver.ofSlice F hF sF).X)
    (hY : IsDeligneMumford (StackOver.ofSlice G hG sG).X)
    (v : Sheaf.RingedToposMorphism (Et F hF sF) (Fl A))
    (w : Sheaf.RingedToposMorphism (Et G hG sG) (Fl B))
    (φ : Sheaf.RingedToposMorphism (Fl A) (Fl B))
    (L : Mods (Fl A) ⥤ Mods (Fl B)) [L.IsEquivalence] [L.Additive]
    (b : Sheaf.modulePullback (Fl A) (Fl B) φ ≅ L)
    {T : Type*} [Category* T]
    (P : T ⥤ DerivedCategory (Mods (Et F hF sF)))
    (Q : T ⥤ DerivedCategory (Mods (Et G hG sG))) :
    letI := derived_monoidal_structure (Fl A)
    letI := derived_monoidal_structure (Fl B)
    letI := derived_symmetric_monoidal_tensor (Fl A)
    letI := derived_symmetric_monoidal_tensor (Fl B)
    letI := derivedSheafMonoidalClosedData (Fl A)
    letI := derivedSheafMonoidalClosedData (Fl B)
    let R := Sheaf.ringedToposTotalLeftPullback (Fl A) (Fl B) φ
    letI : R.Braided := Sheaf.pullback_symmetric_monoidal _ _ φ
    (∀ Z, IsIso (monoidalInternalDualComparison R Z)) →
    let M := P ⋙ Sheaf.ringedToposTotalLeftPullback (Et F hF sF) (Fl A) v
    let N := Q ⋙ Sheaf.ringedToposTotalLeftPullback (Et G hG sG) (Fl B) w
    ∀ j : M ⋙ R ≅ N,
    let D := P.op ⋙ DmStackDualComplex F hF sF A hX v (derivedSheafMonoidalClosedData (Fl A))
    let E := Q.op ⋙ DmStackDualComplex G hG sG B hY w (derivedSheafMonoidalClosedData (Fl B))
    let U := MonoidalClosed.internalHom.flip.obj (𝟙_ (DerivedCategory (Mods (Fl A))))
    let V := MonoidalClosed.internalHom.flip.obj (𝟙_ (DerivedCategory (Mods (Fl B))))
    letI : (Sheaf.modulePullback (Fl A) (Fl B) φ).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Fl A) (Fl B) φ).choose
    ∃ (a : R ≅ L.mapDerivedCategory) (i : D ⋙ L.mapDerivedCategory ≅ E)
      (hD : D = M.op ⋙ U) (hE : E = N.op ⋙ V),
      (∀ K : CochainComplex (Mods (Fl A)) ℤ, a.hom.app (DerivedCategory.Q.obj K) =
        (Sheaf.ringedToposPullbackCochainComparison (Fl A) (Fl B) φ).app K ≫
          DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex b.hom (ComplexShape.up ℤ)).app K) ≫
            L.mapDerivedCategoryFactors.inv.app K) ∧ ∀ X : T,
      i.hom.app (op X) ≫ (eqToIso hE).hom.app (op X) =
        a.inv.app (D.obj (op X)) ≫ R.map ((eqToIso hD).hom.app (op X)) ≫
          monoidalInternalDualComparison R (M.obj X) ≫ V.map (j.inv.app X).op := by
  intro R hR M N j D E U V
  let := derived_monoidal_structure (Fl A)
  let := derived_monoidal_structure (Fl B)
  let := derived_symmetric_monoidal_tensor (Fl A)
  let := derived_symmetric_monoidal_tensor (Fl B)
  let := derivedSheafMonoidalClosedData (Fl A)
  let := derivedSheafMonoidalClosedData (Fl B)
  let : R.Braided := Sheaf.pullback_symmetric_monoidal _ _ φ
  obtain ⟨a,ha⟩ := markedExactPullbackIso (Fl A) (Fl B) φ L b
  obtain ⟨a₀,i,hD,hE,hi⟩ :=
    markedDualOnSites F G hF hG sF sG A B hX hY v w φ L b P Q hR j
  refine ⟨a, Functor.isoWhiskerLeft D (a.symm ≪≫ a₀) ≪≫ i, hD, hE, ha, fun X => ?_⟩
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Category.assoc, hi]
  erw [a₀.hom_inv_id_app_assoc]

end HodgeAtoms.Stack
