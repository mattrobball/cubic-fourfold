module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.flf_dual_compare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.api
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.dual_inclusion_equivariance

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

local notation "pback" => Scheme.Modules.pullback
local notation "pf" => FiniteLocallyFreeSheaf.pullback
local notation "δ" => FiniteLocallyFreeSheaf.pullbackDualIso
local notation "ev" => FiniteLocallyFreeSheaf.evalIso
local notation "pc" => FiniteLocallyFreeSheaf.pullbackComp
local notation3 "D[" f "]" => CategoryTheory.Functor.map FiniteLocallyFreeSheaf.dualFunctor (Quiver.Hom.op f)

set_option backward.isDefEq.respectTransparency false in
/-- On a cartesian square of closed immersions the conormal comparison is the conormal map of
the underlying commutative square. -/
theorem conormalCartesianMap_eq_squareMap {U U' P P' : Scheme.{0}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U} {r : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : IsPullback i' g r i) :
    Stack.conormalCartesianMap sq = Stack.conormalSquareMap sq.w := by
  obtain ⟨Φ, hΦ, hdef⟩ := Stack.conormalSquareMap_spec sq.w
  have hk := Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq
  have hι : eqToHom (congrArg Scheme.IdealSheafData.sheaf hk.symm) ≫ i'.ker.sheafι =
      (i.ker.comap r).sheafι := by
    have transport : ∀ (A B : P'.IdealSheafData) (e : A = B),
        eqToHom (congrArg Scheme.IdealSheafData.sheaf e) ≫ B.sheafι = A.sheafι := by
      intro A B e
      subst B
      rw [eqToHom_refl]
      exact Category.id_comp _
    exact transport _ _ hk.symm
  have hΦeq : Φ = i.ker.pullbackSheafHom r ≫
      eqToHom (congrArg Scheme.IdealSheafData.sheaf hk.symm) := by
    apply (cancel_mono i'.ker.sheafι).mp
    calc Φ ≫ i'.ker.sheafι =
          (Scheme.Modules.pullback r).map i.ker.sheafι ≫
            (Scheme.Modules.pullbackObjUnitIso r).hom := hΦ
      _ = i.ker.pullbackSheafHom r ≫ (i.ker.comap r).sheafι :=
        (Scheme.IdealSheafData.pullbackSheafHom_sheafι _ _).symm
      _ = (i.ker.pullbackSheafHom r ≫
          eqToHom (congrArg Scheme.IdealSheafData.sheaf hk.symm)) ≫ i'.ker.sheafι := by
        exact (Category.assoc (i.ker.pullbackSheafHom r) _ _).trans
          (congrArg (fun k => i.ker.pullbackSheafHom r ≫ k) hι) |>.symm
  rw [Stack.conormalCartesianMap_eq, hdef, hΦeq]

private theorem flfEqToHom_hom {X : Scheme.{0}} {P Q : FiniteLocallyFreeSheaf X} (h : P = Q) :
    (eqToHom h).hom = eqToHom (congrArg (fun F => F.obj) h) := by
  subst h
  rfl

private theorem conjugateCastChase {C : Type*} [Category C] {a b c d e f : C} (h1 : a = b)
    (m : b ⟶ c) (h2 : c = d) (n : d ⟶ e) (h3 : e = f) (h4 : f = e) :
    eqToHom h1 ≫ m ≫ (eqToHom h2 ≫ n ≫ eqToHom h3) ≫ eqToHom h4 =
      eqToHom h1 ≫ m ≫ eqToHom h2 ≫ n := by
  subst h1 h2 h3
  simp

private theorem insertCastChase {C : Type*} [Category C] {a b c c' d₁ d₂ e f : C}
    (x : a = b) (x₁ : a = c') (x₂ : c' = b) (p : b ⟶ c) (y₁ : c = d₁) (y₂ : d₁ = d₂)
    (y₃ : d₂ = c) (g : c ⟶ e) (z : e ⟶ f) :
    eqToHom x ≫ p ≫ g ≫ z =
      eqToHom x₁ ≫ eqToHom x₂ ≫ p ≫ eqToHom y₁ ≫ eqToHom y₂ ≫ eqToHom y₃ ≫ g ≫ z := by
  subst x₁ x₂ y₁ y₂
  simp

/-- The tautological inclusion pulled back along `e` is the dualized inclusion of the pulled
back quotient. -/
theorem tautologicalInclusion_pullback {D P Z : Scheme.{0}} (e : D ⟶ P) (π : P ⟶ Z)
    (θ : D ⟶ Z) (he : e ≫ π = θ) (E : FiniteLocallyFreeSheaf Z)
    (A0 B0 : FiniteLocallyFreeSheaf P) (dB0 : B0 ⟶ A0.dual)
    (Q : (pf π).obj E.dual ⟶ A0) (incl0 : B0 ⟶ (pf π).obj E)
    (hincl0 : incl0 = dB0 ≫ D[Q] ≫ (δ π E.dual).inv ≫ (pf π).map (ev E).inv)
    (t : B0.obj ⟶ (pback π).obj E.obj)
    (ht : t = incl0.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E))
    (A B : FiniteLocallyFreeSheaf D) (hA : (pf e).obj A0 = A) (hB : (pf e).obj B0 = B)
    (hAo : (pback e).obj A0.obj = A.obj) (hBo : B.obj = (pback e).obj B0.obj)
    (dB : B.obj ⟶ SheafOfModules.dual A.obj)
    (hdB : dB = eqToHom hBo ≫ (pback e).map dB0.hom ≫ (flfDualCompare e A0).hom ≫
      eqToHom (congrArg SheafOfModules.dual hAo))
    (q1 : (pback π).obj (SheafOfModules.dual E.obj) ⟶ A0.obj)
    (hq1 : Q.hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual) ≫ q1)
    (s : (pback θ).obj (SheafOfModules.dual E.obj) ⟶ A.obj)
    (hs : s = (Scheme.Modules.pullbackCongr he.symm).hom.app (SheafOfModules.dual E.obj) ≫
      (Scheme.Modules.pullbackComp e π).inv.app (SheafOfModules.dual E.obj) ≫
      (pback e).map q1 ≫ eqToHom hAo) :
    ∃ ι : B ⟶ (pf θ).obj E,
      ι = (ObjectProperty.homMk dB : B ⟶ A.dual) ≫
        D[(ObjectProperty.homMk
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj θ E.dual) ≫ s) :
            (pf θ).obj E.dual ⟶ A)] ≫
        (δ θ E.dual).inv ≫ (pf θ).map (ev E).inv ∧
      eqToHom hBo ≫ (pback e).map t ≫ (Scheme.Modules.pullbackComp e π).hom.app E.obj ≫
          (Scheme.Modules.pullbackCongr he).hom.app E.obj =
        ι.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj θ E) := by
  subst he hA hB
  have c1 : (Scheme.Modules.pullbackCongr (rfl : e ≫ π = e ≫ π)).hom.app E.obj = 𝟙 _ := by
    simp [Scheme.Modules.pullbackCongr]
  have c2 : (Scheme.Modules.pullbackCongr (rfl : e ≫ π = e ≫ π)).hom.app
      (SheafOfModules.dual E.obj) = 𝟙 _ := by
    simp [Scheme.Modules.pullbackCongr]
    exact NatTrans.id_app _ _
  refine ⟨(pf e).map incl0 ≫ (pc e π).hom.app E, ?_, ?_⟩
  · have key := dualInclusion_pullback e π (e ≫ π) rfl E A0 B0 dB0 Q
    have e1 : (pf e).map incl0 ≫ (pc e π).hom.app E =
        (pf e).map (dB0 ≫ D[Q] ≫ (δ π E.dual).inv ≫ (pf π).map (ev E).inv) ≫
          (pc e π).hom.app E ≫ eqToHom rfl := by
      rw [hincl0, eqToHom_refl, Category.comp_id]
    rw [e1, key]
    have b1 : (ObjectProperty.homMk dB : (pf e).obj B0 ⟶ ((pf e).obj A0).dual) =
        (pf e).map dB0 ≫ (δ e A0).hom := by
      apply ObjectProperty.hom_ext
      change dB = ((pf e).map dB0).hom ≫ (δ e A0).hom.hom
      have c : (flfDualCompare e A0).hom =
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj e A0.dual).symm ≫
            (δ e A0).hom.hom ≫
            eqToHom (congrArg SheafOfModules.dual
              (FiniteLocallyFreeSheaf.pullback_obj_obj e A0)) := rfl
      rw [hdB, c, FiniteLocallyFreeSheaf.pullback_map_hom]
      exact conjugateCastChase _ _ _ _ _ _
    have s1 : (ObjectProperty.homMk
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (e ≫ π) E.dual) ≫ s) :
            (pf (e ≫ π)).obj E.dual ⟶ (pf e).obj A0) =
        eqToHom (show (pf (e ≫ π)).obj E.dual = (pf (e ≫ π)).obj E.dual by rfl) ≫
          (pc e π).inv.app E.dual ≫ (pf e).map Q := by
      apply ObjectProperty.hom_ext
      change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (e ≫ π) E.dual) ≫ s =
        (eqToHom (show (pf (e ≫ π)).obj E.dual = (pf (e ≫ π)).obj E.dual by rfl)).hom ≫
          ((pc e π).inv.app E.dual).hom ≫ ((pf e).map Q).hom
      rw [flfEqToHom_hom, FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
        FiniteLocallyFreeSheaf.pullback_map_hom, hq1, hs, c2]
      erw [Functor.map_comp, eqToHom_map]
      erw [Category.id_comp]
      simp only [Category.assoc]
      exact insertCastChase _ _ _ _ _ _ _ _ _
    rw [b1, s1]
  · have h1 : ((pf e).map incl0 ≫ (pc e π).hom.app E).hom =
        ((pf e).map incl0).hom ≫ ((pc e π).hom.app E).hom := rfl
    rw [c1, h1, FiniteLocallyFreeSheaf.pullback_map_hom,
      FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom, ht]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- A map into a direct sum is equivariant for a linearization split with weights if it is
equivariant on each summand up to the matching weight. -/
theorem splitEquivariance {C C' : Type*} [Category C] [Category C'] [Preadditive C]
    [Preadditive C'] (Fa Fq : C ⥤ C') [Fa.Additive] [Fq.Additive]
    {EN EO E B : C} (jN : EN ⟶ E) (jO : EO ⟶ E) (prN : E ⟶ EN) (prO : E ⟶ EO)
    (htot : prN ≫ jN + prO ≫ jO = 𝟙 E) (ι : B ⟶ E)
    (cN : Fa.obj EN ⟶ Fq.obj EN) (cO : Fa.obj EO ⟶ Fq.obj EO)
    (σ σ' : Fq.obj EO ⟶ Fq.obj EO) (hσ : σ ≫ σ' = 𝟙 _)
    (linE : Fa.obj E ⟶ Fq.obj E) (linB : Fa.obj B ⟶ Fq.obj B)
    (hEN : Fa.map jN ≫ linE = cN ≫ Fq.map jN)
    (hEO : Fa.map jO ≫ linE = cO ≫ σ' ≫ Fq.map jO)
    (hN : Fa.map (ι ≫ prN) ≫ cN = linB ≫ Fq.map (ι ≫ prN))
    (hO : Fa.map (ι ≫ prO) ≫ cO = linB ≫ Fq.map (ι ≫ prO) ≫ σ) :
    Fa.map ι ≫ linE = linB ≫ Fq.map ι := by
  have hι : (ι ≫ prN) ≫ jN + (ι ≫ prO) ≫ jO = ι := by
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, htot, Category.comp_id]
  have l1 : Fa.map ((ι ≫ prN) ≫ jN) ≫ linE = linB ≫ Fq.map ((ι ≫ prN) ≫ jN) := by
    rw [Fa.map_comp, Fq.map_comp, Category.assoc, hEN, reassoc_of% hN]
  have l2 : Fa.map ((ι ≫ prO) ≫ jO) ≫ linE = linB ≫ Fq.map ((ι ≫ prO) ≫ jO) := by
    rw [Fa.map_comp, Fq.map_comp, Category.assoc, hEO, reassoc_of% hO, reassoc_of% hσ]
  calc Fa.map ι ≫ linE
      = Fa.map ((ι ≫ prN) ≫ jN + (ι ≫ prO) ≫ jO) ≫ linE := by rw [hι]
    _ = linB ≫ Fq.map ((ι ≫ prN) ≫ jN + (ι ≫ prO) ≫ jO) := by
        rw [Fa.map_add, Fq.map_add, Preadditive.add_comp, Preadditive.comp_add, l1, l2]
    _ = linB ≫ Fq.map ι := by rw [hι]

end HodgeAtoms
