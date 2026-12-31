module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import StacksFrontier.AlgebraicGeometry.RegularImmersion.ConormalSequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.conormal_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_flat_conormal_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.action_squares
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.conormal_comp
import StacksFrontier.AlgebraicGeometry.CartierConormal.Basic
import StacksFrontier.AlgebraicGeometry.Conormal.QuotientFactorizationGlue
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleConormal.SectionsClause
import StacksFrontier.AlgebraicGeometry.Thickenings.UniversalConormalGenerators
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj AlgebraicGeometry

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

private def closedImmersionIdealIso {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] :
    i.ker.sheaf ≅ Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom :=
  have hA : ∀ (U : X.Opens) (t : Γ(i.ker.sheaf, U)),
      (i.app U).hom (i.ker.sheafι.app U t) = 0 := by
    intro U t
    have hfg : ∀ {f g : Z ⟶ X} (hfg : f = g),
        (f.app U).hom (i.ker.sheafι.app U t) =
          (Z.presheaf.map (eqToHom (by subst hfg; rfl)).op).hom
            ((g.app U).hom (i.ker.sheafι.app U t)) := by
      rintro f _ rfl; simp
    rw [hfg i.toImage_imageι.symm]
    have hca : ((i.toImage ≫ i.ker.subschemeι).app U).hom (i.ker.sheafι.app U t) =
        (i.toImage.app (i.ker.subschemeι ⁻¹ᵁ U)).hom
          ((i.ker.subschemeι.app U).hom (i.ker.sheafι.app U t)) :=
      congrArg (fun φ : Γ(X, U) ⟶ Γ(Z, _) => φ.hom (i.ker.sheafι.app U t))
        (Scheme.Hom.comp_app i.toImage i.ker.subschemeι U)
    rw [hca, i.ker.subschemeι_app_sheafι_app, map_zero]
    exact map_zero _
  have hB : ∀ (U : X.Opens)
      (t : (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom).val.obj (op U)),
      (show Γ(X, U) from
        ((Stacks.ClosedImmersion.idealSheafι i.toLRSHom.toShHom).val.app (op U)).hom t) ∈
        i.ker.sections U := by
    intro U t
    rw [Scheme.IdealSheafData.mem_sections_iff]
    let x0 : Γ(X, U) :=
      ((Stacks.ClosedImmersion.idealSheafι i.toLRSHom.toShHom).val.app (op U)).hom t
    have hker : (i.app U).hom x0 = 0 := by
      have h := congrArg (fun φ => (φ.val.app (op U)).hom t)
        (kernel.condition (Stacks.RingedSpaceModuleAdjunction.structureSheafModuleHom
          i.toLRSHom.toShHom))
      change (Stacks.RingedSpaceModuleAdjunction.structureSheafModuleHom i.toLRSHom.toShHom).val.app
        (op U) x0 = 0 at h
      rw [Stacks.Immersion.structureSheafModuleHom_val_app] at h
      exact h
    have hfg : ∀ {f g : Z ⟶ X} (hfg : f = g) (a : Γ(X, U)),
        (f.app U).hom a = 0 ↔ (g.app U).hom a = 0 := by
      rintro f _ rfl a; exact Iff.rfl
    have hker' : ((i.toImage ≫ i.ker.subschemeι).app U).hom x0 = 0 :=
      (hfg i.toImage_imageι x0).mpr hker
    have hca : ((i.toImage ≫ i.ker.subschemeι).app U).hom x0 =
        (i.toImage.app (i.ker.subschemeι ⁻¹ᵁ U)).hom ((i.ker.subschemeι.app U).hom x0) :=
      congrArg (fun φ : Γ(X, U) ⟶ Γ(Z, _) => φ.hom x0)
        (Scheme.Hom.comp_app i.toImage i.ker.subschemeι U)
    rw [hca] at hker'
    have hinj : Function.Injective (i.toImage.app (i.ker.subschemeι ⁻¹ᵁ U)).hom :=
      (ConcreteCategory.bijective_of_isIso _).injective
    exact hinj (hker'.trans (map_zero _).symm)
  let ψhom : i.ker.sheaf ⟶ Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom :=
    kernel.lift (Stacks.RingedSpaceModuleAdjunction.structureSheafModuleHom i.toLRSHom.toShHom)
      i.ker.sheafι (by
        ext U t
        change (i.app U.unop).hom (i.ker.sheafι.app U.unop t) = 0
        exact hA U.unop t)
  let ψinv : Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom ⟶ i.ker.sheaf :=
    i.ker.sheafLift (Stacks.ClosedImmersion.idealSheafι i.toLRSHom.toShHom) hB
  have hψhomι : ψhom ≫ Stacks.ClosedImmersion.idealSheafι i.toLRSHom.toShHom = i.ker.sheafι :=
    kernel.lift_ι _ _ _
  have hψinvι : ψinv ≫ i.ker.sheafι = Stacks.ClosedImmersion.idealSheafι i.toLRSHom.toShHom :=
    i.ker.sheafLift_ι _ _
  have : Mono (Stacks.ClosedImmersion.idealSheafι i.toLRSHom.toShHom) :=
    inferInstanceAs (Mono (kernel.ι _))
  { hom := ψhom
    inv := ψinv
    hom_inv_id := by
      apply (cancel_mono i.ker.sheafι).mp
      rw [Category.assoc, hψinvι, hψhomι, Category.id_comp]
    inv_hom_id := by
      apply (cancel_mono (Stacks.ClosedImmersion.idealSheafι i.toLRSHom.toShHom)).mp
      rw [Category.assoc, hψhomι, hψinvι, Category.id_comp] }

private lemma closedImmersionIdealIso_hom_ι {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] :
    (closedImmersionIdealIso i).hom ≫ Stacks.ClosedImmersion.idealSheafι i.toLRSHom.toShHom =
      i.ker.sheafι :=
  kernel.lift_ι _ _ _

private lemma closedImmersionIdealIso_inv_ι {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] :
    (closedImmersionIdealIso i).inv ≫ i.ker.sheafι =
      Stacks.ClosedImmersion.idealSheafι i.toLRSHom.toShHom :=
  i.ker.sheafLift_ι _ _

/-- For any closed immersion `i : Z ⟶ X`, the StacksFrontier conormal sheaf
`Stacks.Conormal.conormalSheaf i` is canonically isomorphic to the TauCeti conormal sheaf
`i.conormal.obj`, via the identification of the two ideal sheaves inside `𝒪_X`. -/
def closedImmersionConormalBridge {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] :
    Stacks.Conormal.conormalSheaf i ≅ i.conormal.obj :=
  Stacks.CartierConormal.conormalSheafIsoPullbackSelf i ≪≫
    (Scheme.Modules.pullback i).mapIso (closedImmersionIdealIso i).symm ≪≫
    i.conormalObjIsoPullbackKer.symm

private lemma modulePullback_map_eq {A B : Scheme.{u}} (f : A ⟶ B) {M N : B.Modules}
    (φ : M ⟶ N) :
    (Stacks.RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom).map φ =
      (Scheme.Modules.pullback f).map φ := rfl

private lemma closedImmersionIdealIso_pullback_eq {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] (comm : i' ≫ q = h ≫ i)
    (Φ : (Stacks.RingedSpaceModuleAdjunction.modulePullback q.toLRSHom.toShHom).obj i.ker.sheaf ⟶
      i'.ker.sheaf)
    (hΦι : Φ ≫ i'.ker.sheafι =
      (Stacks.RingedSpaceModuleAdjunction.modulePullback q.toLRSHom.toShHom).map i.ker.sheafι ≫
        Stacks.RingedSpaceModuleAdjunction.modulePullbackUnitToUnit q.toLRSHom.toShHom) :
    (Stacks.RingedSpaceModuleAdjunction.modulePullback q.toLRSHom.toShHom).map
        (closedImmersionIdealIso i).hom ≫
      Stacks.ClosedImmersion.idealSheafMap (Stacks.Immersion.toShHom_square comm) ≫
      (closedImmersionIdealIso i').inv = Φ := by
  apply (cancel_mono i'.ker.sheafι).mp
  rw [Category.assoc, Category.assoc, closedImmersionIdealIso_inv_ι,
    Stacks.ClosedImmersion.idealSheafMap_comp_ι, ← Functor.map_comp_assoc,
    closedImmersionIdealIso_hom_ι, hΦι]

private lemma closedImmersionIdealIso_pullbackCompIso {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] (comm : i' ≫ q = h ≫ i) :
    (Scheme.Modules.pullback h).map
        ((Scheme.Modules.pullback i).map (closedImmersionIdealIso i).hom) ≫
      (Stacks.ClosedImmersion.pullbackCompIso (Stacks.Immersion.toShHom_square comm)
        (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom)).hom =
    (Scheme.Modules.pullbackComp h i).hom.app i.ker.sheaf ≫
      (Scheme.Modules.pullbackCongr comm.symm).hom.app i.ker.sheaf ≫
      (Scheme.Modules.pullbackComp i' q).inv.app i.ker.sheaf ≫
      (Stacks.RingedSpaceModuleAdjunction.modulePullback i'.toLRSHom.toShHom).map
        ((Stacks.RingedSpaceModuleAdjunction.modulePullback q.toLRSHom.toShHom).map
          (closedImmersionIdealIso i).hom) := by
  have h1' : (Scheme.Modules.pullback h).map
        ((Scheme.Modules.pullback i).map (closedImmersionIdealIso i).hom) ≫
      (Scheme.Modules.pullbackComp h i).hom.app _ =
      (Scheme.Modules.pullbackComp h i).hom.app i.ker.sheaf ≫
        (Scheme.Modules.pullback (h ≫ i)).map (closedImmersionIdealIso i).hom :=
    (Scheme.Modules.pullbackComp h i).hom.naturality (closedImmersionIdealIso i).hom
  have h2' : (Scheme.Modules.pullback (h ≫ i)).map (closedImmersionIdealIso i).hom ≫
      (Scheme.Modules.pullbackCongr comm.symm).hom.app _ =
      (Scheme.Modules.pullbackCongr comm.symm).hom.app i.ker.sheaf ≫
        (Scheme.Modules.pullback (i' ≫ q)).map (closedImmersionIdealIso i).hom :=
    (Scheme.Modules.pullbackCongr comm.symm).hom.naturality (closedImmersionIdealIso i).hom
  have h3' : (Scheme.Modules.pullback (i' ≫ q)).map (closedImmersionIdealIso i).hom ≫
      (Scheme.Modules.pullbackComp i' q).inv.app _ =
      (Scheme.Modules.pullbackComp i' q).inv.app i.ker.sheaf ≫
        (Scheme.Modules.pullback i').map
          ((Scheme.Modules.pullback q).map (closedImmersionIdealIso i).hom) :=
    (Scheme.Modules.pullbackComp i' q).inv.naturality (closedImmersionIdealIso i).hom
  let M := Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom
  have hcomp1 : ((Stacks.RingedSpaceModuleAdjunction.modulePullbackComp
        h.toLRSHom.toShHom i.toLRSHom.toShHom).app M).inv =
      (Scheme.Modules.pullbackComp h i).hom.app M := rfl
  have hcomp2 : ((Stacks.RingedSpaceModuleAdjunction.modulePullbackComp
        i'.toLRSHom.toShHom q.toLRSHom.toShHom).app M).hom =
      (Scheme.Modules.pullbackComp i' q).inv.app M := rfl
  have hcongr_aux : ∀ {f g : U' ⟶ P} (e : f = g),
      ((Stacks.RingedSpaceModuleAdjunction.modulePullbackCongr
        (congrArg (fun k : U' ⟶ P => k.toLRSHom.toShHom) e)).app M).hom =
      (Scheme.Modules.pullbackCongr e).hom.app M := by
    rintro f _ rfl
    rfl
  have hcongr : ((Stacks.RingedSpaceModuleAdjunction.modulePullbackCongr
        (Stacks.Immersion.toShHom_square comm).symm).app M).hom =
      (Scheme.Modules.pullbackCongr comm.symm).hom.app M :=
    hcongr_aux comm.symm
  have hdef : (Stacks.ClosedImmersion.pullbackCompIso (Stacks.Immersion.toShHom_square comm) M).hom =
      (Scheme.Modules.pullbackComp h i).hom.app M ≫
        (Scheme.Modules.pullbackCongr comm.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp i' q).inv.app M := by
    dsimp only [Stacks.ClosedImmersion.pullbackCompIso, Iso.trans_hom, Iso.symm_hom]
    rw [hcomp1, hcongr, hcomp2]
  rw [hdef, reassoc_of% h1', reassoc_of% h2', h3', modulePullback_map_eq i', modulePullback_map_eq q]

/-- For any commutative square of closed immersions `i' ≫ q = h ≫ i`, the bridge
`closedImmersionConormalBridge` intertwines `Stacks.Immersion.immersionConormalSheafMap` with
`HodgeAtoms.Stack.conormalSquareMap`. -/
theorem closedImmersionConormalBridge_naturality {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] (comm : i' ≫ q = h ≫ i) :
    (Scheme.Modules.pullback h).map (closedImmersionConormalBridge i).inv ≫
        Stacks.Immersion.immersionConormalSheafMap i' i h q
          (Stacks.Immersion.toShHom_square comm) ≫
        (closedImmersionConormalBridge i').hom =
      HodgeAtoms.Stack.conormalSquareMap comm := by
  obtain ⟨Φ, hΦι, hsq⟩ := HodgeAtoms.Stack.conormalSquareMap_spec comm
  rw [hsq, Stacks.Immersion.immersionConormalSheafMap_eq_pullback_idealSheafMap,
    modulePullback_map_eq h]
  dsimp only [closedImmersionConormalBridge, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv]
  have h1 : (Stacks.CartierConormal.conormalSheafIsoPullbackSelf i).inv ≫
      (Stacks.Immersion.conormalSheafSelfIso i).inv =
      𝟙 ((Scheme.Modules.pullback i).obj (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom)) := by
    rw [Stacks.Immersion.conormalSheafSelfIso_eq_symm_conormalSheafIsoPullbackSelf]
    exact (Stacks.CartierConormal.conormalSheafIsoPullbackSelf i).inv_hom_id
  have h2 : (Stacks.Immersion.conormalSheafSelfIso i').hom ≫
      (Stacks.CartierConormal.conormalSheafIsoPullbackSelf i').hom =
      𝟙 ((Stacks.RingedSpaceModuleAdjunction.modulePullback i'.toLRSHom.toShHom).obj
        (Stacks.ClosedImmersion.idealSheaf i'.toLRSHom.toShHom)) := by
    rw [Stacks.Immersion.conormalSheafSelfIso_eq_symm_conormalSheafIsoPullbackSelf]
    exact (Stacks.CartierConormal.conormalSheafIsoPullbackSelf i').inv_hom_id
  have hL1 : (Scheme.Modules.pullback h).map
        ((i.conormalObjIsoPullbackKer.hom ≫
            (Scheme.Modules.pullback i).map (closedImmersionIdealIso i).hom) ≫
          (Stacks.CartierConormal.conormalSheafIsoPullbackSelf i).inv) ≫
      (Scheme.Modules.pullback h).map (Stacks.Immersion.conormalSheafSelfIso i).inv =
      (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.hom ≫
        (Scheme.Modules.pullback h).map
          ((Scheme.Modules.pullback i).map (closedImmersionIdealIso i).hom) := by
    rw [← Functor.map_comp, Category.assoc, h1, Category.comp_id, Functor.map_comp]
  have hR1 : (Stacks.RingedSpaceModuleAdjunction.modulePullback i'.toLRSHom.toShHom).map
        (Stacks.ClosedImmersion.idealSheafMap (Stacks.Immersion.toShHom_square comm)) ≫
      (Stacks.Immersion.conormalSheafSelfIso i').hom ≫
      (Stacks.CartierConormal.conormalSheafIsoPullbackSelf i').hom ≫
      (Scheme.Modules.pullback i').map (closedImmersionIdealIso i').inv ≫
      i'.conormalObjIsoPullbackKer.inv =
      (Stacks.RingedSpaceModuleAdjunction.modulePullback i'.toLRSHom.toShHom).map
        (Stacks.ClosedImmersion.idealSheafMap (Stacks.Immersion.toShHom_square comm) ≫
          (closedImmersionIdealIso i').inv) ≫
        i'.conormalObjIsoPullbackKer.inv := by
    rw [← modulePullback_map_eq i' (closedImmersionIdealIso i').inv,
      reassoc_of% h2, Functor.map_comp, Category.assoc]
  have hunit : Stacks.RingedSpaceModuleAdjunction.modulePullbackUnitToUnit q.toLRSHom.toShHom =
      (Scheme.Modules.pullbackObjUnitIso q).hom :=
    (Scheme.Modules.pullbackObjUnitIso_hom q).symm
  have hΦι' : Φ ≫ i'.ker.sheafι =
      (Stacks.RingedSpaceModuleAdjunction.modulePullback q.toLRSHom.toShHom).map i.ker.sheafι ≫
        Stacks.RingedSpaceModuleAdjunction.modulePullbackUnitToUnit q.toLRSHom.toShHom := by
    rw [modulePullback_map_eq q, hunit]
    exact hΦι
  have hΦ_eq := closedImmersionIdealIso_pullback_eq comm Φ hΦι'
  have hpull_nat := closedImmersionIdealIso_pullbackCompIso comm
  rw [← Category.assoc ((Scheme.Modules.pullback h).map _),
    ← Category.assoc ((Scheme.Modules.pullback h).map _), hL1,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, hR1,
    ← Category.assoc ((Scheme.Modules.pullback h).map ((Scheme.Modules.pullback i).map _)),
    hpull_nat, Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc ((Stacks.RingedSpaceModuleAdjunction.modulePullback i'.toLRSHom.toShHom).map _),
    ← Functor.map_comp, hΦ_eq, modulePullback_map_eq i']

/-- For closed immersions `s : Z ⟶ E` and `j : E ⟶ W` with `s` an `H₁`-regular immersion,
the TauCeti conormal sequence `0 → s^* C_{E/W} → C_{Z/W} → C_{Z/E} → 0` built from
`HodgeAtoms.Stack.conormalSquareMap` is short exact and locally split. -/
theorem conormalSequence_shortExact_locallySplit {Z E W : Scheme.{u}}
    (s : Z ⟶ E) (j : E ⟶ W) [IsClosedImmersion s] [IsClosedImmersion j]
    (hs : Stacks.AlgebraicGeometry.RegularIdealSheaf.IsH1RegularImmersion s) :
    let α : (Scheme.Modules.pullback s).obj j.conormal.obj ⟶ (s ≫ j).conormal.obj :=
      HodgeAtoms.Stack.conormalSquareMap (i := j) (i' := s ≫ j) (h := s) (q := 𝟙 W)
        (Category.comp_id (s ≫ j))
    let β : (s ≫ j).conormal.obj ⟶ s.conormal.obj :=
      (Scheme.Modules.pullbackId Z).inv.app (s ≫ j).conormal.obj ≫
        HodgeAtoms.Stack.conormalSquareMap (i := s ≫ j) (i' := s) (h := 𝟙 Z) (q := j)
          (Category.id_comp (s ≫ j)).symm
    ∃ w : α ≫ β = 0,
      (ShortComplex.mk α β w).ShortExact ∧
      ∀ x : Z, ∃ U : Z.Opens, x ∈ U ∧
        ∃ r : (SheafOfModules.overFunctor Z.ringCatSheaf U).obj (s ≫ j).conormal.obj ⟶
          (SheafOfModules.overFunctor Z.ringCatSheaf U).obj
            ((Scheme.Modules.pullback s).obj j.conormal.obj),
          (SheafOfModules.overFunctor Z.ringCatSheaf U).map α ≫ r = 𝟙 _ := by
  intro α β
  let SC₀ : ShortComplex Z.Modules := Stacks.Immersion.conormalSequenceShortComplex s j
  let e₁ : SC₀.X₁ ≅ (Scheme.Modules.pullback s).obj j.conormal.obj :=
    (Scheme.Modules.pullback s).mapIso (closedImmersionConormalBridge j)
  let e₂ : SC₀.X₂ ≅ (s ≫ j).conormal.obj := closedImmersionConormalBridge (s ≫ j)
  let e₃ : SC₀.X₃ ≅ s.conormal.obj := closedImmersionConormalBridge s
  have hcomm₁₂ : e₁.hom ≫ α = SC₀.f ≫ e₂.hom := by
    have hn : e₁.inv ≫ SC₀.f ≫ e₂.hom = α :=
      closedImmersionConormalBridge_naturality (i := j) (i' := s ≫ j) (h := s) (q := 𝟙 W)
        (Category.comp_id (s ≫ j))
    rw [← hn, Iso.hom_inv_id_assoc]
  have hcomm₂₃ : e₂.hom ≫ β = SC₀.g ≫ e₃.hom := by
    have hn : (Scheme.Modules.pullback (𝟙 Z)).map e₂.inv ≫
        Stacks.Immersion.immersionConormalSheafMap s (s ≫ j) (𝟙 Z) j
          (Stacks.Immersion.toShHom_square (Category.id_comp (s ≫ j)).symm) ≫
        e₃.hom =
        HodgeAtoms.Stack.conormalSquareMap (i := s ≫ j) (i' := s) (h := 𝟙 Z) (q := j)
          (Category.id_comp (s ≫ j)).symm :=
      closedImmersionConormalBridge_naturality (i := s ≫ j) (i' := s) (h := 𝟙 Z) (q := j)
        (Category.id_comp (s ≫ j)).symm
    have hnat : e₂.hom ≫ (Scheme.Modules.pullbackId Z).inv.app (s ≫ j).conormal.obj =
        (Scheme.Modules.pullbackId Z).inv.app SC₀.X₂ ≫ (Scheme.Modules.pullback (𝟙 Z)).map e₂.hom :=
      (Scheme.Modules.pullbackId Z).inv.naturality e₂.hom
    dsimp only [β]
    rw [reassoc_of% hnat, ← hn, ← Functor.map_comp_assoc, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    dsimp only [SC₀, Stacks.Immersion.conormalSequenceShortComplex,
      Stacks.Immersion.conormalSequenceRightMap]
    rw [Category.assoc]
    have hid : (Scheme.Modules.pullbackId Z).inv.app
        (Stacks.ClosedImmersion.conormalSheaf (s ≫ j).liftCoborder.toLRSHom.toShHom) =
        ((Stacks.RingedSpaceModuleAdjunction.modulePullbackId
          Z.toLocallyRingedSpace.toRingedSpace).app
            (Stacks.ClosedImmersion.conormalSheaf (s ≫ j).liftCoborder.toLRSHom.toShHom)).inv := rfl
    rw [hid]
  have hw : α ≫ β = 0 := by
    apply (cancel_epi e₁.hom).mp
    rw [← Category.assoc, hcomm₁₂, Category.assoc, hcomm₂₃,
      ← Category.assoc, SC₀.zero, zero_comp, comp_zero]
  let eSC : SC₀ ≅ ShortComplex.mk α β hw :=
    ShortComplex.isoMk e₁ e₂ e₃ hcomm₁₂ hcomm₂₃
  have hSE : (ShortComplex.mk α β hw).ShortExact :=
    ShortComplex.shortExact_of_iso eSC
      (Stacks.AlgebraicGeometry.RegularIdealSheaf.conormalSequence_shortExact s j hs)
  refine ⟨hw, hSE, fun x => ?_⟩
  obtain ⟨U, hxU, ⟨spl⟩⟩ :=
    Stacks.AlgebraicGeometry.RegularIdealSheaf.conormalSequence_locallySplit s j hs x
  let F := SheafOfModules.overFunctor Z.ringCatSheaf U
  refine ⟨U, hxU, F.map e₂.inv ≫ spl.r ≫ F.map e₁.hom, ?_⟩
  have hf : F.map α ≫ F.map e₂.inv = F.map e₁.inv ≫ F.map SC₀.f := by
    rw [← F.map_comp, ← F.map_comp]
    congr 1
    have h := congrArg (fun φ => e₁.inv ≫ φ ≫ e₂.inv) hcomm₁₂
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h
  have hfr : F.map SC₀.f ≫ spl.r = 𝟙 (F.obj SC₀.X₁) := spl.f_r
  rw [reassoc_of% hf, reassoc_of% hfr, ← F.map_comp, Iso.inv_hom_id, F.map_id]

/-- For equivariant closed immersions `s : Z ⟶ E` and `j : E ⟶ W` over `S` under a flat group
scheme `G`, the right-hand map `β : C_{Z/W} ⟶ C_{Z/E}` of the conormal sequence intertwines the
inverse equivariant conormal comparisons of `s ≫ j` and `s`. -/
theorem equivariantConormalPullbackIso_comp_rightMap {S : Scheme.{u}} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z E W : Over S} [ModObj G Z] [ModObj G E] [ModObj G W]
    (s : Z ⟶ E) (j : E ⟶ W)
    [IsClosedImmersion s.left] [IsClosedImmersion j.left]
    [IsModHom G s] [IsModHom G j] :
    letI : IsClosedImmersion (s ≫ j).left := IsClosedImmersion.comp s.left j.left
    let β : (s ≫ j).left.conormal.obj ⟶ s.left.conormal.obj :=
      (Scheme.Modules.pullbackId Z.left).inv.app (s ≫ j).left.conormal.obj ≫
        HodgeAtoms.Stack.conormalSquareMap (i := (s ≫ j).left) (i' := s.left) (h := 𝟙 Z.left)
          (q := j.left) (Category.id_comp (s ≫ j).left).symm
    (equivariantConormalPullbackIso (G := G) (s ≫ j)).inv ≫
        (Scheme.Modules.pullback (ModObj.smul (M := G) (X := Z)).left).map β =
      (Scheme.Modules.pullback (snd G Z).left).map β ≫
        (equivariantConormalPullbackIso (G := G) s).inv := by
  have : IsClosedImmersion (s ≫ j).left := IsClosedImmersion.comp s.left j.left
  intro β
  have : IsModHom G (s ≫ j) := inferInstance
  have hsq_sj := equivariantActionSquares (G := G) (s ≫ j)
  have hsq_s := equivariantActionSquares (G := G) s
  have : IsClosedImmersion (G ◁ (s ≫ j)).left :=
    MorphismProperty.of_isPullback hsq_sj.1.flip inferInstance
  have : IsClosedImmersion (G ◁ s).left :=
    MorphismProperty.of_isPullback hsq_s.1.flip inferInstance
  have : Flat (snd G E).left := hsq_s.2.2.1
  let sq_s_q := hsq_s.1
  have hiso_s : IsIso (HodgeAtoms.Stack.conormalCartesianMap sq_s_q) :=
    HodgeAtoms.Stack.relativeAmbientDifferenceFlatConormalIso sq_s_q
  let aZ := (ModObj.smul (M := G) (X := Z)).left
  let qZ := (snd G Z).left
  let aE := (ModObj.smul (M := G) (X := E)).left
  let qE := (snd G E).left
  let aW := (ModObj.smul (M := G) (X := W)).left
  let qW := (snd G W).left
  let cβ : s.left ≫ j.left = 𝟙 Z.left ≫ (s ≫ j).left := (Category.id_comp (s ≫ j).left).symm
  let cβG : (G ◁ s).left ≫ (G ◁ j).left = 𝟙 (G ⊗ Z).left ≫ (G ◁ (s ≫ j)).left := by
    rw [Category.id_comp, ← Over.comp_left, ← MonoidalCategory.whiskerLeft_comp]
  let M : Z.left.Modules := (s ≫ j).left.conormal.obj
  have hcomp_sq (fZ : (G ⊗ Z).left ⟶ Z.left) (fE : (G ⊗ E).left ⟶ E.left)
      (fW : (G ⊗ W).left ⟶ W.left)
      (csj : (G ◁ (s ≫ j)).left ≫ fW = fZ ≫ (s ≫ j).left)
      (cs : (G ◁ s).left ≫ fE = fZ ≫ s.left)
      (hj : (G ◁ j).left ≫ fW = fE ≫ j.left) :
      (Scheme.Modules.pullback fZ).map β ≫ HodgeAtoms.Stack.conormalSquareMap cs =
        HodgeAtoms.Stack.conormalSquareMap csj ≫
          (Scheme.Modules.pullbackId (G ⊗ Z).left).inv.app _ ≫
          HodgeAtoms.Stack.conormalSquareMap cβG := by
    have hL : (Scheme.Modules.pullback fZ).map (HodgeAtoms.Stack.conormalSquareMap cβ) ≫
        HodgeAtoms.Stack.conormalSquareMap cs =
        (Scheme.Modules.pullbackComp fZ (𝟙 Z.left)).hom.app M ≫
          HodgeAtoms.Stack.conormalSquareMap
            (show (G ◁ s).left ≫ (fE ≫ j.left) = (fZ ≫ 𝟙 Z.left) ≫ (s ≫ j).left by
              rw [Category.comp_id, ← Category.assoc, cs, Category.assoc]; rfl) :=
      conormalSquareMap_pasting cβ cs _
    have hR : (Scheme.Modules.pullback (𝟙 (G ⊗ Z).left)).map
          (HodgeAtoms.Stack.conormalSquareMap csj) ≫
        HodgeAtoms.Stack.conormalSquareMap cβG =
        (Scheme.Modules.pullbackComp (𝟙 (G ⊗ Z).left) fZ).hom.app M ≫
          HodgeAtoms.Stack.conormalSquareMap
            (show (G ◁ s).left ≫ ((G ◁ j).left ≫ fW) = (𝟙 (G ⊗ Z).left ≫ fZ) ≫ (s ≫ j).left by
              rw [Category.id_comp, ← Category.assoc, ← Over.comp_left,
                ← MonoidalCategory.whiskerLeft_comp, csj]) :=
      conormalSquareMap_pasting csj cβG _
    have hmid := conormalSquareMap_congr
      (show (G ◁ s).left ≫ (fE ≫ j.left) = (fZ ≫ 𝟙 Z.left) ≫ (s ≫ j).left by
        rw [Category.comp_id, ← Category.assoc, cs, Category.assoc]; rfl)
      (show (G ◁ s).left ≫ ((G ◁ j).left ≫ fW) = (𝟙 (G ⊗ Z).left ≫ fZ) ≫ (s ≫ j).left by
        rw [Category.id_comp, ← Category.assoc, ← Over.comp_left,
          ← MonoidalCategory.whiskerLeft_comp, csj])
      hj.symm (by simp)
    have hnat : HodgeAtoms.Stack.conormalSquareMap csj ≫
        (Scheme.Modules.pullbackId (G ⊗ Z).left).inv.app (G ◁ (s ≫ j)).left.conormal.obj =
        (Scheme.Modules.pullbackId (G ⊗ Z).left).inv.app ((Scheme.Modules.pullback fZ).obj M) ≫
        (Scheme.Modules.pullback (𝟙 (G ⊗ Z).left)).map (HodgeAtoms.Stack.conormalSquareMap csj) :=
      (Scheme.Modules.pullbackId (G ⊗ Z).left).inv.naturality
        (HodgeAtoms.Stack.conormalSquareMap csj)
    have hR' : HodgeAtoms.Stack.conormalSquareMap csj ≫
        (Scheme.Modules.pullbackId (G ⊗ Z).left).inv.app _ ≫
        HodgeAtoms.Stack.conormalSquareMap cβG =
        (Scheme.Modules.pullbackId (G ⊗ Z).left).inv.app ((Scheme.Modules.pullback fZ).obj M) ≫
          (Scheme.Modules.pullbackComp (𝟙 (G ⊗ Z).left) fZ).hom.app M ≫
          HodgeAtoms.Stack.conormalSquareMap
            (show (G ◁ s).left ≫ ((G ◁ j).left ≫ fW) = (𝟙 (G ⊗ Z).left ≫ fZ) ≫ (s ≫ j).left by
              rw [Category.id_comp, ← Category.assoc, ← Over.comp_left,
                ← MonoidalCategory.whiskerLeft_comp, csj]) := by
      rw [reassoc_of% hnat, hR]
    have hid_eq : (Scheme.Modules.pullback fZ).map ((Scheme.Modules.pullbackId Z.left).inv.app M) ≫
        (Scheme.Modules.pullbackComp fZ (𝟙 Z.left)).hom.app M ≫
        (Scheme.Modules.pullbackCongr (by simp : fZ ≫ 𝟙 Z.left = 𝟙 (G ⊗ Z).left ≫ fZ)).hom.app M =
        (Scheme.Modules.pullbackId (G ⊗ Z).left).inv.app ((Scheme.Modules.pullback fZ).obj M) ≫
        (Scheme.Modules.pullbackComp (𝟙 (G ⊗ Z).left) fZ).hom.app M := by
      have hL1 := Stacks.Conormal.pullback_map_pullbackId_inv_comp_pullbackComp_hom fZ M
      have hR1 := Stacks.Conormal.pullbackId_inv_comp_pullbackComp_id_hom fZ M
      have hL2 : (Scheme.Modules.pullback fZ).map ((Scheme.Modules.pullbackId Z.left).inv.app M) ≫
          (Scheme.Modules.pullbackComp fZ (𝟙 Z.left)).hom.app M =
          (Scheme.Modules.pullbackCongr (Category.comp_id fZ).symm).hom.app M := by
        have hm := congrArg (· ≫ (Scheme.Modules.pullbackCongr (Category.comp_id fZ).symm).hom.app M) hL1
        calc (Scheme.Modules.pullback fZ).map ((Scheme.Modules.pullbackId Z.left).inv.app M) ≫
              (Scheme.Modules.pullbackComp fZ (𝟙 Z.left)).hom.app M
            = (Scheme.Modules.pullback fZ).map ((Scheme.Modules.pullbackId Z.left).inv.app M) ≫
                (Scheme.Modules.pullbackComp fZ (𝟙 Z.left)).hom.app M ≫
                ((Scheme.Modules.pullbackCongr (Category.comp_id fZ).symm).inv.app M ≫
                  (Scheme.Modules.pullbackCongr (Category.comp_id fZ).symm).hom.app M) := by
              rw [Iso.inv_hom_id_app]
              exact congrArg _ (Category.comp_id _).symm
          _ = ((Scheme.Modules.pullback fZ).map ((Scheme.Modules.pullbackId Z.left).inv.app M) ≫
                (Scheme.Modules.pullbackComp fZ (𝟙 Z.left)).hom.app M ≫
                (Scheme.Modules.pullbackCongr (Category.comp_id fZ).symm).inv.app M) ≫
                (Scheme.Modules.pullbackCongr (Category.comp_id fZ).symm).hom.app M := by
              simp only [Category.assoc]
          _ = (Scheme.Modules.pullbackCongr (Category.comp_id fZ).symm).hom.app M := by
              rw [hm]
              exact Category.id_comp _
      have hR2 : (Scheme.Modules.pullbackId (G ⊗ Z).left).inv.app ((Scheme.Modules.pullback fZ).obj M) ≫
          (Scheme.Modules.pullbackComp (𝟙 (G ⊗ Z).left) fZ).hom.app M =
          (Scheme.Modules.pullbackCongr (Category.id_comp fZ).symm).hom.app M := by
        have hm := congrArg (· ≫ (Scheme.Modules.pullbackCongr (Category.id_comp fZ).symm).hom.app M) hR1
        calc (Scheme.Modules.pullbackId (G ⊗ Z).left).inv.app ((Scheme.Modules.pullback fZ).obj M) ≫
              (Scheme.Modules.pullbackComp (𝟙 (G ⊗ Z).left) fZ).hom.app M
            = (Scheme.Modules.pullbackId (G ⊗ Z).left).inv.app ((Scheme.Modules.pullback fZ).obj M) ≫
                (Scheme.Modules.pullbackComp (𝟙 (G ⊗ Z).left) fZ).hom.app M ≫
                ((Scheme.Modules.pullbackCongr (Category.id_comp fZ).symm).inv.app M ≫
                  (Scheme.Modules.pullbackCongr (Category.id_comp fZ).symm).hom.app M) := by
              rw [Iso.inv_hom_id_app]
              exact congrArg _ (Category.comp_id _).symm
          _ = ((Scheme.Modules.pullbackId (G ⊗ Z).left).inv.app ((Scheme.Modules.pullback fZ).obj M) ≫
                (Scheme.Modules.pullbackComp (𝟙 (G ⊗ Z).left) fZ).hom.app M ≫
                (Scheme.Modules.pullbackCongr (Category.id_comp fZ).symm).inv.app M) ≫
                (Scheme.Modules.pullbackCongr (Category.id_comp fZ).symm).hom.app M := by
              simp only [Category.assoc]
          _ = (Scheme.Modules.pullbackCongr (Category.id_comp fZ).symm).hom.app M := by
              rw [hm]
              exact Category.id_comp _
      rw [← Category.assoc, hL2, hR2]
      exact pullbackCongr_hom_app_trans (Category.comp_id fZ).symm
        (by simp : fZ ≫ 𝟙 Z.left = 𝟙 (G ⊗ Z).left ≫ fZ) M
    dsimp only [β]
    rw [Functor.map_comp, Category.assoc, hL, hmid, hR', reassoc_of% hid_eq]
  have ha_j : (G ◁ j).left ≫ aW = aE ≫ j.left :=
    (congrArg Over.Hom.left (IsModHom.smul_hom (A := G) (f := j))).symm
  have hq_j : (G ◁ j).left ≫ qW = qE ≫ j.left :=
    congrArg Over.Hom.left (CartesianMonoidalCategory.whiskerLeft_snd G j)
  have hhom : (equivariantConormalPullbackIso (G := G) (s ≫ j)).hom ≫
      (Scheme.Modules.pullback qZ).map β =
      (Scheme.Modules.pullback aZ).map β ≫ (equivariantConormalPullbackIso (G := G) s).hom := by
    have : Mono (HodgeAtoms.Stack.conormalCartesianMap sq_s_q) := IsIso.mono_of_iso _
    apply (cancel_mono (HodgeAtoms.Stack.conormalCartesianMap sq_s_q)).mp
    rw [Category.assoc, Category.assoc,
      equivariantConormalPullbackIso_hom_comp (G := G) s hsq_s.2.1 sq_s_q]
    have hcart_q : HodgeAtoms.Stack.conormalCartesianMap sq_s_q =
        HodgeAtoms.Stack.conormalSquareMap sq_s_q.w :=
      HodgeAtoms.Stack.conormalCartesianMap_eq_conormalSquareMap sq_s_q
    have hcart_a : HodgeAtoms.Stack.conormalCartesianMap hsq_s.2.1 =
        HodgeAtoms.Stack.conormalSquareMap hsq_s.2.1.w :=
      HodgeAtoms.Stack.conormalCartesianMap_eq_conormalSquareMap hsq_s.2.1
    have hcart_sj_q : HodgeAtoms.Stack.conormalCartesianMap hsq_sj.1 =
        HodgeAtoms.Stack.conormalSquareMap hsq_sj.1.w :=
      HodgeAtoms.Stack.conormalCartesianMap_eq_conormalSquareMap hsq_sj.1
    have hcart_sj_a : HodgeAtoms.Stack.conormalCartesianMap hsq_sj.2.1 =
        HodgeAtoms.Stack.conormalSquareMap hsq_sj.2.1.w :=
      HodgeAtoms.Stack.conormalCartesianMap_eq_conormalSquareMap hsq_sj.2.1
    rw [hcart_q, hcart_a, hcomp_sq qZ qE qW hsq_sj.1.w sq_s_q.w hq_j,
      hcomp_sq aZ aE aW hsq_sj.2.1.w hsq_s.2.1.w ha_j,
      ← hcart_sj_q, ← hcart_sj_a, ← Category.assoc,
      equivariantConormalPullbackIso_hom_comp (G := G) (s ≫ j) hsq_sj.2.1 hsq_sj.1]
  have hinv := congrArg (fun φ => (equivariantConormalPullbackIso (G := G) (s ≫ j)).inv ≫ φ ≫
    (equivariantConormalPullbackIso (G := G) s).inv) hhom
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using hinv.symm

/-- For equivariant closed immersions `s : Z ⟶ E` and `j : E ⟶ W` over `S` under a flat group
scheme `G`, the left-hand map `α : s^* C_{E/W} ⟶ C_{Z/W}` of the conormal sequence intertwines
the pullback of the inverse equivariant conormal comparison of `j` with that of `s ≫ j`. -/
theorem equivariantConormalPullbackIso_comp_leftMap {S : Scheme.{u}} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z E W : Over S} [ModObj G Z] [ModObj G E] [ModObj G W]
    (s : Z ⟶ E) (j : E ⟶ W)
    [IsClosedImmersion s.left] [IsClosedImmersion j.left]
    [IsModHom G s] [IsModHom G j] :
    letI : IsClosedImmersion (s ≫ j).left := IsClosedImmersion.comp s.left j.left
    let α : (Scheme.Modules.pullback s.left).obj j.left.conormal.obj ⟶ (s ≫ j).left.conormal.obj :=
      HodgeAtoms.Stack.conormalSquareMap (i := j.left) (i' := (s ≫ j).left) (h := s.left)
        (q := 𝟙 W.left) (Category.comp_id (s ≫ j).left)
    let aZ := (ModObj.smul (M := G) (X := Z)).left
    let qZ := (snd G Z).left
    let aE := (ModObj.smul (M := G) (X := E)).left
    let qE := (snd G E).left
    let Gs := (G ◁ s).left
    let ha : Gs ≫ aE = aZ ≫ s.left :=
      (congrArg Over.Hom.left (IsModHom.smul_hom (A := G) (f := s))).symm
    let hq : Gs ≫ qE = qZ ≫ s.left :=
      congrArg Over.Hom.left (CartesianMonoidalCategory.whiskerLeft_snd G s)
    let θ : (Scheme.Modules.pullback qZ).obj
          ((Scheme.Modules.pullback s.left).obj j.left.conormal.obj) ⟶
        (Scheme.Modules.pullback aZ).obj
          ((Scheme.Modules.pullback s.left).obj j.left.conormal.obj) :=
      (Scheme.Modules.pullbackComp qZ s.left).hom.app _ ≫
        (Scheme.Modules.pullbackCongr hq.symm).hom.app _ ≫
        (Scheme.Modules.pullbackComp Gs qE).inv.app _ ≫
        (Scheme.Modules.pullback Gs).map (equivariantConormalPullbackIso (G := G) j).inv ≫
        (Scheme.Modules.pullbackComp Gs aE).hom.app _ ≫
        (Scheme.Modules.pullbackCongr ha).hom.app _ ≫
        (Scheme.Modules.pullbackComp aZ s.left).inv.app _
    (Scheme.Modules.pullback qZ).map α ≫ (equivariantConormalPullbackIso (G := G) (s ≫ j)).inv =
      θ ≫ (Scheme.Modules.pullback aZ).map α := by
  have : IsClosedImmersion (s ≫ j).left := IsClosedImmersion.comp s.left j.left
  intro α aZ qZ aE qE Gs ha hq θ
  have : IsModHom G (s ≫ j) := inferInstance
  have hsq_sj := equivariantActionSquares (G := G) (s ≫ j)
  have hsq_j := equivariantActionSquares (G := G) j
  have : IsClosedImmersion (G ◁ (s ≫ j)).left :=
    MorphismProperty.of_isPullback hsq_sj.1.flip inferInstance
  have : IsClosedImmersion (G ◁ j).left :=
    MorphismProperty.of_isPullback hsq_j.1.flip inferInstance
  have : Flat (snd G W).left := hsq_sj.2.2.1
  let sq_sj_q := hsq_sj.1
  have hiso_sj : IsIso (HodgeAtoms.Stack.conormalCartesianMap sq_sj_q) :=
    HodgeAtoms.Stack.relativeAmbientDifferenceFlatConormalIso sq_sj_q
  let cα : (s ≫ j).left ≫ 𝟙 W.left = s.left ≫ j.left := Category.comp_id (s ≫ j).left
  let cαG : (G ◁ (s ≫ j)).left ≫ 𝟙 (G ⊗ W).left = Gs ≫ (G ◁ j).left := by
    rw [Category.comp_id, ← Over.comp_left, ← MonoidalCategory.whiskerLeft_comp]
  have hcomp_sq (fZ : (G ⊗ Z).left ⟶ Z.left) (fE : (G ⊗ E).left ⟶ E.left)
      (fW : (G ⊗ W).left ⟶ W.left)
      (hf : Gs ≫ fE = fZ ≫ s.left)
      (csj : (G ◁ (s ≫ j)).left ≫ fW = fZ ≫ (s ≫ j).left)
      (cj : (G ◁ j).left ≫ fW = fE ≫ j.left) :
      (Scheme.Modules.pullback fZ).map α ≫ HodgeAtoms.Stack.conormalSquareMap csj =
        (Scheme.Modules.pullbackComp fZ s.left).hom.app _ ≫
          (Scheme.Modules.pullbackCongr hf.symm).hom.app _ ≫
          (Scheme.Modules.pullbackComp Gs fE).inv.app _ ≫
          (Scheme.Modules.pullback Gs).map (HodgeAtoms.Stack.conormalSquareMap cj) ≫
          HodgeAtoms.Stack.conormalSquareMap cαG := by
    have houterR : (G ◁ (s ≫ j)).left ≫ (𝟙 (G ⊗ W).left ≫ fW) = (Gs ≫ fE) ≫ j.left := by
      rw [Category.id_comp, Category.assoc, ← cj, ← Category.assoc, ← Over.comp_left,
        ← MonoidalCategory.whiskerLeft_comp]
    have houterL : (G ◁ (s ≫ j)).left ≫ (fW ≫ 𝟙 W.left) = (fZ ≫ s.left) ≫ j.left := by
      rw [Category.comp_id, csj, Category.assoc]; rfl
    have hL := conormalSquareMap_pasting cα csj houterL
    have hR := conormalSquareMap_pasting cj cαG houterR
    have hmid := conormalSquareMap_congr houterL houterR (by simp) hf.symm
    have hR' : (Scheme.Modules.pullbackComp Gs fE).inv.app _ ≫
        (Scheme.Modules.pullback Gs).map (HodgeAtoms.Stack.conormalSquareMap cj) ≫
        HodgeAtoms.Stack.conormalSquareMap cαG =
        HodgeAtoms.Stack.conormalSquareMap houterR := by
      rw [hR, Iso.inv_hom_id_app_assoc]
    dsimp only [α]
    rw [hL, hmid, ← hR']
  let θ_hom : (Scheme.Modules.pullback aZ).obj
        ((Scheme.Modules.pullback s.left).obj j.left.conormal.obj) ⟶
      (Scheme.Modules.pullback qZ).obj
        ((Scheme.Modules.pullback s.left).obj j.left.conormal.obj) :=
    (Scheme.Modules.pullbackComp aZ s.left).hom.app _ ≫
      (Scheme.Modules.pullbackCongr ha.symm).hom.app _ ≫
      (Scheme.Modules.pullbackComp Gs aE).inv.app _ ≫
      (Scheme.Modules.pullback Gs).map (equivariantConormalPullbackIso (G := G) j).hom ≫
      (Scheme.Modules.pullbackComp Gs qE).hom.app _ ≫
      (Scheme.Modules.pullbackCongr hq).hom.app _ ≫
      (Scheme.Modules.pullbackComp qZ s.left).inv.app _
  have hθ_inv_hom : θ ≫ θ_hom = 𝟙 _ := by
    dsimp only [θ, θ_hom]
    simp only [Category.assoc]
    have hc1 : (Scheme.Modules.pullbackCongr ha).hom.app j.left.conormal.obj ≫
        (Scheme.Modules.pullbackCongr ha.symm).hom.app j.left.conormal.obj = 𝟙 _ := by
      rw [pullbackCongr_hom_app_trans ha ha.symm]; simp [Scheme.Modules.pullbackCongr]
    have hc2 : (Scheme.Modules.pullbackCongr hq.symm).hom.app j.left.conormal.obj ≫
        (Scheme.Modules.pullbackCongr hq).hom.app j.left.conormal.obj = 𝟙 _ := by
      rw [pullbackCongr_hom_app_trans hq.symm hq]; simp [Scheme.Modules.pullbackCongr]
    rw [Iso.inv_hom_id_app_assoc, reassoc_of% hc1, Iso.hom_inv_id_app_assoc,
      ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.inv_hom_id_app_assoc, reassoc_of% hc2, Iso.hom_inv_id_app]
    rfl
  have hhom : (Scheme.Modules.pullback aZ).map α ≫
      (equivariantConormalPullbackIso (G := G) (s ≫ j)).hom =
      θ_hom ≫ (Scheme.Modules.pullback qZ).map α := by
    have : Mono (HodgeAtoms.Stack.conormalCartesianMap sq_sj_q) := IsIso.mono_of_iso _
    apply (cancel_mono (HodgeAtoms.Stack.conormalCartesianMap sq_sj_q)).mp
    rw [Category.assoc, Category.assoc,
      equivariantConormalPullbackIso_hom_comp (G := G) (s ≫ j) hsq_sj.2.1 sq_sj_q]
    have hcart_sj_q : HodgeAtoms.Stack.conormalCartesianMap sq_sj_q =
        HodgeAtoms.Stack.conormalSquareMap sq_sj_q.w :=
      HodgeAtoms.Stack.conormalCartesianMap_eq_conormalSquareMap sq_sj_q
    have hcart_sj_a : HodgeAtoms.Stack.conormalCartesianMap hsq_sj.2.1 =
        HodgeAtoms.Stack.conormalSquareMap hsq_sj.2.1.w :=
      HodgeAtoms.Stack.conormalCartesianMap_eq_conormalSquareMap hsq_sj.2.1
    have hcart_j_q : HodgeAtoms.Stack.conormalCartesianMap hsq_j.1 =
        HodgeAtoms.Stack.conormalSquareMap hsq_j.1.w :=
      HodgeAtoms.Stack.conormalCartesianMap_eq_conormalSquareMap hsq_j.1
    have hcart_j_a : HodgeAtoms.Stack.conormalCartesianMap hsq_j.2.1 =
        HodgeAtoms.Stack.conormalSquareMap hsq_j.2.1.w :=
      HodgeAtoms.Stack.conormalCartesianMap_eq_conormalSquareMap hsq_j.2.1
    rw [hcart_sj_q, hcart_sj_a,
      hcomp_sq aZ aE (ModObj.smul (M := G) (X := W)).left ha hsq_sj.2.1.w hsq_j.2.1.w,
      hcomp_sq qZ qE (snd G W).left hq sq_sj_q.w hsq_j.1.w]
    dsimp only [θ_hom]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    have hc2 : (Scheme.Modules.pullbackCongr hq).hom.app j.left.conormal.obj ≫
        (Scheme.Modules.pullbackCongr hq.symm).hom.app j.left.conormal.obj = 𝟙 _ := by
      rw [pullbackCongr_hom_app_trans hq hq.symm]; simp [Scheme.Modules.pullbackCongr]
    rw [reassoc_of% hc2, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
      ← hcart_j_q, equivariantConormalPullbackIso_hom_comp (G := G) j hsq_j.2.1 hsq_j.1, hcart_j_a]
  have hres := congrArg (fun φ => θ ≫ φ ≫ (equivariantConormalPullbackIso (G := G) (s ≫ j)).inv) hhom
  simpa only [Category.assoc, reassoc_of% hθ_inv_hom, Iso.hom_inv_id, Category.comp_id] using hres.symm

end HodgeAtoms
