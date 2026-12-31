module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.conormal_chart_descent
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».stack_layer.generate_singleton_mem_fppf
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_add_compose_chartwise.descent
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.conormal_comp
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import StacksFrontier.AlgebraicGeometry.Descent.DescentDataReindex
import StacksFrontier.AlgebraicGeometry.Groupoids.QuasicoherentFromBase
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_cover_refinement

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

attribute [local irreducible] AlgebraicGeometry.Scheme.Modules.pullbackComp
  AlgebraicGeometry.Scheme.Modules.pullbackCongr HodgeAtoms.Stack.dualPullbackIsoOfIso

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false


/-- The pullback comparison of a finite locally free module depends only on the arrow:
equal arrows give comparisons differing by the congruence along the equality of their bases. -/
theorem stackFiniteLocallyFree_trans_congr {F : StackInGroupoids.{u}}
    (N : StackFiniteLocallyFreeModule F)
    {P Q : Pseudofunctor.CoGrothendieck F.toSchPseudofunctor} {f₁ f₂ : P ⟶ Q} (h : f₁ = f₂) :
    stackFiniteLocallyFree_trans N f₁ =
      eqToIso (congrArg (fun g => (FiniteLocallyFreeSheaf.pullback g).obj (N.pullback Q))
        (congrArg (fun k : P ⟶ Q => k.base) h)) ≪≫ stackFiniteLocallyFree_trans N f₂ := by
  subst h
  simp

/-- The dual pullback comparison depends only on the base morphism: if two comparison
isomorphisms differ by the congruence along an equality of base morphisms, their dual
comparisons differ by the congruence of module pullbacks. -/
theorem dualPullbackIsoOfIso_congr {T' T : Scheme.{u}} {g₁ g₂ : T' ⟶ T} (h : g₁ = g₂)
    (E : FiniteLocallyFreeSheaf T) (E' : FiniteLocallyFreeSheaf T')
    (e₁ : (FiniteLocallyFreeSheaf.pullback g₁).obj E ≅ E')
    (e₂ : (FiniteLocallyFreeSheaf.pullback g₂).obj E ≅ E')
    (he : e₁ = eqToIso (congrArg (fun g => (FiniteLocallyFreeSheaf.pullback g).obj E) h) ≪≫ e₂) :
    (Scheme.Modules.pullbackCongr h).hom.app E.dual.obj ≫
      (dualPullbackIsoOfIso g₂ E E' e₂).hom =
    (dualPullbackIsoOfIso g₁ E E' e₁).hom := by
  subst h
  subst he
  simp [Scheme.Modules.pullbackCongr]

/-- Express the descent condition on a pair of projections identified with
the canonical projections of the fiber product. -/
theorem conormal_descent_of_projections {U V W : Scheme.{u}} (e : V ⟶ U)
    {M P : U.Modules} (g : (Scheme.Modules.pullback e).obj M ⟶
      (Scheme.Modules.pullback e).obj P)
    (l r : W ⟶ V) (h : r ≫ e = l ≫ e)
    (hw : W = pullback e e) (hl : HEq l (pullback.fst e e)) (hr : HEq r (pullback.snd e e))
    (hk : (Scheme.Modules.pullbackComp r e).inv.app M ≫
          (Scheme.Modules.pullback r).map g ≫ (Scheme.Modules.pullbackComp r e).hom.app P ≫
          (Scheme.Modules.pullbackCongr h).hom.app P =
        (Scheme.Modules.pullbackCongr h).hom.app M ≫
          (Scheme.Modules.pullbackComp l e).inv.app M ≫
          (Scheme.Modules.pullback l).map g ≫ (Scheme.Modules.pullbackComp l e).hom.app P) :
      (Scheme.Modules.pullback (pullback.snd e e)).map
          g ≫
        (Scheme.Modules.pullbackComp (pullback.snd e e) e).hom.app
          P ≫
          (Scheme.Modules.pullbackCongr
            (pullback.condition (f := e) (g := e)).symm).hom.app
            P ≫
            (Scheme.Modules.pullbackComp (pullback.fst e e) e).inv.app
              P =
        ((Scheme.Modules.pullbackComp (pullback.snd e e) e).hom.app
            M ≫
          (Scheme.Modules.pullbackCongr
            (pullback.condition (f := e) (g := e)).symm).hom.app
            M ≫
            (Scheme.Modules.pullbackComp (pullback.fst e e) e).inv.app
              M) ≫
          (Scheme.Modules.pullback (pullback.fst e e)).map
            g := by
  subst W
  have el := eq_of_heq hl
  have er := eq_of_heq hr
  subst l r
  apply (cancel_epi ((Scheme.Modules.pullbackComp (pullback.snd e e) e).inv.app M)).mp
  apply (cancel_mono ((Scheme.Modules.pullbackComp (pullback.fst e e) e).hom.app P)).mp
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact hk

/-- Compute one leg of the double overlap by naturality on the refining chart. -/
theorem conormal_descent_leg {F X : StackInGroupoids.{u}} {f : StackInGroupoids.Hom F X}
    (N : StackFiniteLocallyFreeModule F) {A B0 D : ClosedBaseChangeChart f}
    {b0 : schemePointObject B0.t ⟶ schemePointObject A.t} {a0 : B0.u ⟶ A.u}
    {b1D : schemePointObject D.t ⟶ schemePointObject B0.t} {a1D : D.u ⟶ B0.u}
    (sq0 : IsPullback B0.immersion a0.base b0.base A.immersion)
    [IsIso (conormalCartesianMap sq0)]
    (sq1D : IsPullback D.immersion a1D.base b1D.base B0.immersion)
    (sq1A : IsPullback D.immersion (a1D ≫ a0).base (b1D ≫ b0).base A.immersion)
    (qB : (N.pullback B0.u).dual.obj ⟶ B0.immersion.conormal.obj)
    (qD : (N.pullback D.u).dual.obj ⟶ D.immersion.conormal.obj)
    (hn : (Scheme.Modules.pullback a1D.base).map qB ≫ conormalCartesianMap sq1D =
        (dualPullbackIsoOfIso a1D.base (N.pullback B0.u) (N.pullback D.u)
          (stackFiniteLocallyFree_trans N a1D)).hom ≫ qD) :
    let q' : (Scheme.Modules.pullback a0.base).obj (N.pullback A.u).dual.obj ⟶
      B0.immersion.conormal.obj :=
    (dualPullbackIsoOfIso a0.base (N.pullback A.u) (N.pullback B0.u)
      (stackFiniteLocallyFree_trans N a0)).hom ≫ qB
    (Scheme.Modules.pullbackComp a1D.base a0.base).inv.app
          (N.pullback A.u).dual.obj ≫
          (Scheme.Modules.pullback a1D.base).map (q' ≫ inv (conormalCartesianMap sq0)) ≫
          (Scheme.Modules.pullbackComp a1D.base a0.base).hom.app
            A.immersion.conormal.obj ≫ conormalCartesianMap sq1A =
        (dualPullbackIsoOfIso (a1D.base ≫ a0.base) (N.pullback A.u) (N.pullback D.u)
          (stackFiniteLocallyFree_trans N (a1D ≫ a0))).hom ≫ qD := by
    intro q'
    have hadd1 : (Scheme.Modules.pullbackComp a1D.base a0.base).hom.app
          A.immersion.conormal.obj ≫ conormalCartesianMap sq1A =
        (Scheme.Modules.pullback a1D.base).map (conormalCartesianMap sq0) ≫
          conormalCartesianMap sq1D := by
      have h := conormalCartesianMap_pullback_addCompose sq0 sq1A sq1D
        (rfl : a1D.base ≫ a0.base = (a1D ≫ a0).base)
      simpa [Scheme.Modules.pullbackCongr] using h
    rw [hadd1, ← Functor.map_comp_assoc]
    have hqq : ((q' ≫ inv (conormalCartesianMap sq0)) ≫ conormalCartesianMap sq0) = q' := by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [hqq, dualPullbackIsoOfIso_trans_comp N a1D a0]
    dsimp only [q']
    rw [Functor.map_comp, Category.assoc, hn]
    simp only [Category.assoc]

/-- Naturality of the local maps on the double chart implies descent. -/
theorem conormal_double_chart_descent {F X : StackInGroupoids.{u}} {f : StackInGroupoids.Hom F X}
    (N : StackFiniteLocallyFreeModule F) (good : ClosedBaseChangeChart f → Prop)
    (pull : ∀ (B A : ClosedBaseChangeChart f) (_ : good A)
      (b : schemePointObject B.t ⟶ schemePointObject A.t), Smooth (show B.T ⟶ A.T from b.base) →
        good B)
    (q : ∀ A : ClosedBaseChangeChart f, good A → ((N.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj))
    (natural : ∀ (B A : ClosedBaseChangeChart f) (hB : good B) (hA : good A) (a : B.u ⟶ A.u)
        (b : schemePointObject B.t ⟶ schemePointObject A.t)
        (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow = B.arrow ≫ b)
        (sq : IsPullback B.immersion a.base b.base A.immersion),
        (Scheme.Modules.pullback a.base).map (q A hA) ≫ conormalCartesianMap sq =
          (dualPullbackIsoOfIso a.base (N.pullback A.u) (N.pullback B.u)
            (stackFiniteLocallyFree_trans N a)).hom ≫ q B hB)
    {A B0 : ClosedBaseChangeChart f} (hB0 : good B0)
    {b0 : schemePointObject B0.t ⟶ schemePointObject A.t} {a0 : B0.u ⟶ A.u}
    (ha0comm : (Pseudofunctor.CoGrothendieck.map f).map a0 ≫ A.arrow = B0.arrow ≫ b0)
    (hb0sm : Smooth (show B0.T ⟶ A.T from b0.base))
    (hb0surj : Surjective (show B0.T ⟶ A.T from b0.base))
    (sq0 : IsPullback B0.immersion a0.base b0.base A.immersion)
    [IsIso (conormalCartesianMap sq0)] :
    let q' : (Scheme.Modules.pullback a0.base).obj (N.pullback A.u).dual.obj ⟶
      B0.immersion.conormal.obj :=
    (dualPullbackIsoOfIso a0.base (N.pullback A.u) (N.pullback B0.u)
      (stackFiniteLocallyFree_trans N a0)).hom ≫ q B0 hB0
    (Scheme.Modules.pullback (pullback.snd a0.base a0.base)).map
          (q' ≫ inv (conormalCartesianMap sq0)) ≫
        (Scheme.Modules.pullbackComp (pullback.snd a0.base a0.base) a0.base).hom.app
          A.immersion.conormal.obj ≫
          (Scheme.Modules.pullbackCongr
            (pullback.condition (f := a0.base) (g := a0.base)).symm).hom.app
            A.immersion.conormal.obj ≫
            (Scheme.Modules.pullbackComp (pullback.fst a0.base a0.base) a0.base).inv.app
              A.immersion.conormal.obj =
        ((Scheme.Modules.pullbackComp (pullback.snd a0.base a0.base) a0.base).hom.app
            (N.pullback A.u).dual.obj ≫
          (Scheme.Modules.pullbackCongr
            (pullback.condition (f := a0.base) (g := a0.base)).symm).hom.app
            (N.pullback A.u).dual.obj ≫
            (Scheme.Modules.pullbackComp (pullback.fst a0.base a0.base) a0.base).inv.app
              (N.pullback A.u).dual.obj) ≫
          (Scheme.Modules.pullback (pullback.fst a0.base a0.base)).map
            (q' ≫ inv (conormalCartesianMap sq0)) := by
    intro q'
    have : Smooth b0.base := hb0sm
    have : Surjective b0.base := hb0surj
    refine (exists_commonClosedBaseChangeChart b0 b0 a0 a0 ha0comm ha0comm sq0 sq0).elim fun D h =>
      h.elim fun a1D h => h.elim fun a2D h => h.elim fun b1D h => h.elim fun b2D h => ?_
    have hcomm1D := h.1
    have hcomm2D := h.2.1
    have sq1D := h.2.2.1
    have sq2D := h.2.2.2.1
    have sqDT := h.2.2.2.2.2.1
    have hacompD := h.2.2.2.2.2.2.1
    have hbcompD := h.2.2.2.2.2.2.2.1
    have hproj := h.2.2.2.2.2.2.2.2
    have : Smooth b1D.base := (smooth_surjective_fst_of_isPullback sqDT).1
    have hDgood : good D := pull D B0 hB0 b1D inferInstance
    have sq1A : IsPullback D.immersion (a1D ≫ a0).base (b1D ≫ b0).base A.immersion :=
      isPullback_chartMap (by
        rw [Functor.map_comp, Category.assoc, ha0comm, ← Category.assoc, hcomm1D,
          Category.assoc])
    have sq2A : IsPullback D.immersion (a2D ≫ a0).base (b2D ≫ b0).base A.immersion :=
      isPullback_chartMap (by
        rw [Functor.map_comp, Category.assoc, ha0comm, ← Category.assoc, hcomm2D,
          Category.assoc])
    have : Smooth b2D.base := (smooth_surjective_snd_of_isPullback sqDT).1
    have : Smooth (b1D ≫ b0).base := inferInstanceAs (Smooth (b1D.base ≫ b0.base))
    have : Smooth (b2D ≫ b0).base := inferInstanceAs (Smooth (b2D.base ≫ b0.base))
    have : IsIso (conormalCartesianMap sq1A) :=
      relativeAmbientDifferenceFlatConormalIso sq1A
    have key1 := conormal_descent_leg N sq0 sq1D sq1A (q B0 hB0) (q D hDgood)
      (natural D B0 hDgood hB0 a1D b1D hcomm1D sq1D)
    have key2 := conormal_descent_leg N sq0 sq2D sq2A (q B0 hB0) (q D hDgood)
      (natural D B0 hDgood hB0 a2D b2D hcomm2D sq2D)
    have hbase : a2D.base ≫ a0.base = a1D.base ≫ a0.base :=
      congrArg (fun k : D.u ⟶ A.u => k.base) hacompD.symm
    have hb : (b2D ≫ b0).base = (b1D ≫ b0).base :=
      congrArg (fun k : schemePointObject D.t ⟶ schemePointObject A.t => k.base) hbcompD.symm
    refine conormal_descent_of_projections a0.base (M := (N.pullback A.u).dual.obj)
      (P := A.immersion.conormal.obj) (q' ≫ inv (conormalCartesianMap sq0))
      a1D.base a2D.base hbase hproj.1 hproj.2.1 hproj.2.2 ?_
    apply (cancel_mono (conormalCartesianMap sq1A)).mp
    have hc := conormalCartesianMap_congr sq2A sq1A hbase hb
    have hd := dualPullbackIsoOfIso_congr hbase (N.pullback A.u) (N.pullback D.u)
      (stackFiniteLocallyFree_trans N (a2D ≫ a0))
      (stackFiniteLocallyFree_trans N (a1D ≫ a0))
      (stackFiniteLocallyFree_trans_congr N hacompD.symm)
    simp only [Category.assoc]
    rw [hc, key2, key1]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ q D hDgood) hd) |>.symm

/-- Descent of a conormal map along one fixed good smooth surjective cover: the descended
map on the chart and its factorization along the cover, with surjectivity. -/
theorem conormalMap_descend_factor {F X : StackInGroupoids.{u}} {f : StackInGroupoids.Hom F X}
    (N : StackFiniteLocallyFreeModule F) (good : ClosedBaseChangeChart f → Prop)
    (pull : ∀ (B A : ClosedBaseChangeChart f) (_ : good A)
      (b : schemePointObject B.t ⟶ schemePointObject A.t), Smooth (show B.T ⟶ A.T from b.base) →
        good B)
    (q : ∀ A : ClosedBaseChangeChart f, good A → ((N.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj))
    (epi : ∀ A hA, Epi (q A hA))
    (natural : ∀ (B A : ClosedBaseChangeChart f) (hB : good B) (hA : good A) (a : B.u ⟶ A.u)
        (b : schemePointObject B.t ⟶ schemePointObject A.t)
        (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow = B.arrow ≫ b)
        (sq : IsPullback B.immersion a.base b.base A.immersion),
        (Scheme.Modules.pullback a.base).map (q A hA) ≫ conormalCartesianMap sq =
          (dualPullbackIsoOfIso a.base (N.pullback A.u) (N.pullback B.u)
            (stackFiniteLocallyFree_trans N a)).hom ≫ q B hB)
    {A B0 : ClosedBaseChangeChart f} (hB0 : good B0)
    {b0 : schemePointObject B0.t ⟶ schemePointObject A.t} {a0 : B0.u ⟶ A.u}
    (ha0comm : (Pseudofunctor.CoGrothendieck.map f).map a0 ≫ A.arrow = B0.arrow ≫ b0)
    (hb0sm : Smooth (show B0.T ⟶ A.T from b0.base))
    (hb0surj : Surjective (show B0.T ⟶ A.T from b0.base)) :
    ∃ qA : (N.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj,
      (Scheme.Modules.pullback a0.base).map qA ≫
          conormalCartesianMap (isPullback_chartMap ha0comm) =
        (dualPullbackIsoOfIso a0.base (N.pullback A.u) (N.pullback B0.u)
          (stackFiniteLocallyFree_trans N a0)).hom ≫ q B0 hB0 ∧
      Epi qA := by
  have sq0 : IsPullback B0.immersion a0.base b0.base A.immersion :=
    isPullback_chartMap ha0comm
  have : Smooth b0.base := hb0sm
  have : Surjective b0.base := hb0surj
  have hsm_a0 := smooth_surjective_fst_of_isPullback sq0.flip
  have : Smooth a0.base := hsm_a0.1
  have : Surjective a0.base := hsm_a0.2
  have : Flat a0.base := inferInstance
  have : Flat b0.base := inferInstance
  have hcover0 := sieve_ofArrows_singleton_mem_fpqc_of_smooth a0.base
  have : IsIso (conormalCartesianMap sq0) :=
    relativeAmbientDifferenceFlatConormalIso sq0
  let q' : (Scheme.Modules.pullback a0.base).obj (N.pullback A.u).dual.obj ⟶
      B0.immersion.conormal.obj :=
    (dualPullbackIsoOfIso a0.base (N.pullback A.u) (N.pullback B0.u)
      (stackFiniteLocallyFree_trans N a0)).hom ≫ q B0 hB0
  have hDesc := conormal_double_chart_descent N good pull q natural hB0 ha0comm hb0sm hb0surj sq0
  refine (conormal_descend_factor_existsUnique hcover0 sq0
    (N.pullback A.u).dual q' hDesc).exists.elim fun qA hqAfac0 => ?_
  have hEpiA : Epi qA := by
    have : (N.pullback A.u).dual.obj.IsQuasicoherent := inferInstance
    have : A.immersion.conormal.obj.IsQuasicoherent := A.immersion.conormal.property
    have : Epi (q B0 hB0) := epi B0 hB0
    have : Epi q' := epi_comp _ _
    apply epi_of_pullback_fpqc a0.base hcover0 qA
    have h1 : (Scheme.Modules.pullback a0.base).map qA =
        q' ≫ inv (conormalCartesianMap sq0) := by
      rw [← hqAfac0, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [h1]
    exact epi_comp _ _
  exact ⟨qA, hqAfac0, hEpiA⟩

end HodgeAtoms
