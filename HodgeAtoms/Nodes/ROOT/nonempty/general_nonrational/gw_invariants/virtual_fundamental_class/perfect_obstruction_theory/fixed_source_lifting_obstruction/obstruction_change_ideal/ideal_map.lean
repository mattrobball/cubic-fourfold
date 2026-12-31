module

public meta import HodgeAtoms.Blueprint.Attr
import StacksFrontier.Deformation.Artin.Obstruction.SectionsTensorBaseChange.ProjectionFormula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
public import TauCeti.RingTheory.Extension.SquareZero.Pushout
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import HodgeAtoms.Nodes.def.stack_layer.proper_space_hom
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.Sigma.Interval
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.SetTheory.Cardinal.Free

public noncomputable section

open CategoryTheory Limits MonoidalClosed Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false
set_option maxRecDepth 4096

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (Et X) RingCat)

/-- Auxiliary lemma for `fixedSourceObstructionChangeIdealIdealMap`: existence of the ideal
map `k` and its effect on sections. -/
private lemma fixedSourceObstructionChangeIdealIdealMap_kAux
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (E : TauCeti.SquareZeroExtension.{u} A R M) (m : M →ₗ[R] N)
    (ha : (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)) ≫
        (Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom)) =
      (Spec.map (CommRingCat.ofHom E.π.toRingHom))) :
    let i := Spec.map (CommRingCat.ofHom E.π.toRingHom)
    let E' := E.pushout m
    let i' := Spec.map (CommRingCat.ofHom E'.π.toRingHom)
    let a' := Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom)
    ∃ k : (Scheme.Modules.pullback a').obj i.ker.sheaf ⟶ i'.ker.sheaf,
      k ≫ i'.ker.sheafι = i.ker.pullbackSheafHom a' ≫ (i.ker.comap a').sheafι ∧
      (∀ ux : Γ(i.ker.sheaf, ⊤),
        i'.ker.sheafι.app ⊤ (k.app ⊤ (Scheme.Hom.pullbackSections a' i.ker.sheaf ⊤ ux)) =
          a'.app ⊤ (i.ker.sheafι.app ⊤ ux)) := by
  intro i E' i' a'
  have hle : i.ker.comap a' ≤ i'.ker := by
    have hmap : i.ker = i'.ker.map a' := by
      dsimp only [i, i', a']
      rw [← Scheme.Hom.ker_comp, ha]
    rw [hmap]
    exact Scheme.IdealSheafData.comap_map_le _ _
  let φ1 : (Scheme.Modules.pullback a').obj i.ker.sheaf ⟶
      SheafOfModules.unit (Spec (CommRingCat.of E'.Ring)).ringCatSheaf :=
    (Scheme.Modules.pullback a').map i.ker.sheafι ≫ (Scheme.Modules.pullbackObjUnitIso a').hom
  have hφ1 : φ1 = i.ker.pullbackSheafHom a' ≫ (i.ker.comap a').sheafι := by
    rw [Scheme.IdealSheafData.pullbackSheafHom_sheafι]
  have hmem : ∀ (U : (Spec (CommRingCat.of E'.Ring)).Opens)
      (s : Γ((Scheme.Modules.pullback a').obj i.ker.sheaf, U)),
      Scheme.Modules.Hom.app φ1 U s ∈ i'.ker.sections U := by
    intro U s
    apply Scheme.IdealSheafData.sections_mono hle U
    have h1 : Scheme.Modules.Hom.app φ1 U s =
        Scheme.Modules.Hom.app (i.ker.pullbackSheafHom a' ≫ (i.ker.comap a').sheafι) U s := by
      rw [hφ1]
    rw [h1]
    have hc : Scheme.Modules.Hom.app (i.ker.pullbackSheafHom a' ≫ (i.ker.comap a').sheafι) U =
        Scheme.Modules.Hom.app (i.ker.pullbackSheafHom a') U ≫
          Scheme.Modules.Hom.app (i.ker.comap a').sheafι U :=
      Scheme.Modules.Hom.comp_app _ _
    rw [hc]
    exact Scheme.IdealSheafData.sheafι_app_mem (i.ker.comap a') U _
  let k : (Scheme.Modules.pullback a').obj i.ker.sheaf ⟶ i'.ker.sheaf :=
    i'.ker.sheafLift φ1 hmem
  refine ⟨k, ?_, ?_⟩
  · rw [Scheme.IdealSheafData.sheafLift_ι, hφ1]
  · intro ux
    have hkι : k ≫ i'.ker.sheafι = φ1 := Scheme.IdealSheafData.sheafLift_ι i'.ker φ1 hmem
    have h1 : Scheme.Modules.Hom.app i'.ker.sheafι ⊤
        (Scheme.Modules.Hom.app k ⊤ (Scheme.Hom.pullbackSections a' i.ker.sheaf ⊤ ux)) =
        Scheme.Modules.Hom.app φ1 ⊤
          (Scheme.Hom.pullbackSections a' i.ker.sheaf ⊤ ux) :=
      congrArg (fun t => Scheme.Modules.Hom.app t ⊤
        (Scheme.Hom.pullbackSections a' i.ker.sheaf ⊤ ux)) hkι
    rw [h1]
    have hnat := Scheme.Hom.pullbackSections_naturality a' i.ker.sheaf ⊤ i.ker.sheafι ux
    have hc : Scheme.Modules.Hom.app φ1 ⊤ =
        Scheme.Modules.Hom.app ((Scheme.Modules.pullback a').map i.ker.sheafι) ⊤ ≫
          Scheme.Modules.Hom.app (Scheme.Modules.pullbackObjUnitIso a').hom ⊤ :=
      Scheme.Modules.Hom.comp_app _ _
    rw [hc]
    change Scheme.Modules.Hom.app (Scheme.Modules.pullbackObjUnitIso a').hom ⊤
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullback a').map i.ker.sheafι) ⊤
        (Scheme.Hom.pullbackSections a' i.ker.sheaf ⊤ ux)) = _
    have hnat' : Scheme.Modules.Hom.app ((Scheme.Modules.pullback a').map i.ker.sheafι) ⊤
        (Scheme.Hom.pullbackSections a' i.ker.sheaf ⊤ ux) =
        Scheme.Hom.pullbackSections a' (SheafOfModules.unit (Spec (CommRingCat.of E.Ring)).ringCatSheaf) ⊤
          (Scheme.Modules.Hom.app i.ker.sheafι ⊤ ux) := hnat
    rw [hnat']
    have hε := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε a'
      (⊤ : (Spec (CommRingCat.of E.Ring)).Opens) (Scheme.Modules.Hom.app i.ker.sheafι ⊤ ux)
    have hεid := Scheme.Modules.sectionsFunctor_ε (⊤ : (Spec (CommRingCat.of E.Ring)).Opens)
    rw [hεid] at hε
    have hεid' := Scheme.Modules.sectionsFunctor_ε (a' ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of E.Ring)).Opens))
    rw [hεid'] at hε
    exact hε

/-- Auxiliary lemma for `fixedSourceObstructionChangeIdealIdealMap`: the pullback description
of the composite `v` on sections, for arbitrary scheme morphisms `i, i', a'` with
`i' ≫ a' = i`. -/
private lemma fixedSourceObstructionChangeIdealIdealMap_vAux'
    {S S' S'' : Scheme.{u}} (i : S ⟶ S') (i' : S ⟶ S'') (a' : S'' ⟶ S')
    (ha : i' ≫ a' = i)
    (F : S'.Modules) (G : S''.Modules)
    (k : (Scheme.Modules.pullback a').obj F ⟶ G) (s : Γ(F, ⊤)) :
    ((Scheme.Modules.pullbackCongr ha.symm).hom.app F ≫
        (Scheme.Modules.pullbackComp i' a').inv.app F ≫
        (Scheme.Modules.pullback i').map k).app ⊤
          (Scheme.Hom.pullbackSections i F ⊤ s) =
      Scheme.Hom.pullbackSections i' G ⊤
        (k.app ⊤ (Scheme.Hom.pullbackSections a' F ⊤ s)) := by
  set v : (Scheme.Modules.pullback i).obj F ⟶ (Scheme.Modules.pullback i').obj G :=
    (Scheme.Modules.pullbackCongr ha.symm).hom.app F ≫
      (Scheme.Modules.pullbackComp i' a').inv.app F ≫
      (Scheme.Modules.pullback i').map k with hv_def
  change v.app ⊤ (Scheme.Hom.pullbackSections i F ⊤ s) =
    Scheme.Hom.pullbackSections i' G ⊤
      (k.app ⊤ (Scheme.Hom.pullbackSections a' F ⊤ s))
  have hcongr := Scheme.Hom.pullbackSectionsLE_congr (g := i) F ⊤ ⊤
    i.preimage_top.ge (g' := i' ≫ a') ha.symm s
  have hself : Scheme.Hom.pullbackSectionsLE i F ⊤ ⊤ i.preimage_top.ge s =
      Scheme.Hom.pullbackSections i F ⊤ s :=
    Scheme.Hom.pullbackSectionsLE_top i F s
  have hself' : Scheme.Hom.pullbackSectionsLE (i' ≫ a') F ⊤ ⊤
      (by simp) s =
      Scheme.Hom.pullbackSections (i' ≫ a') F ⊤ s :=
    Scheme.Hom.pullbackSectionsLE_top (i' ≫ a') F s
  have h1 : ((Scheme.Modules.pullbackCongr ha.symm).hom.app F).app ⊤
      (Scheme.Hom.pullbackSections i F ⊤ s) =
      Scheme.Hom.pullbackSections (i' ≫ a') F ⊤ s := by
    rw [← hself, ← hself']
    exact hcongr
  have h2 := Scheme.Hom.pullbackSections_comp (g := a') (f := i') F ⊤ s
  have h3 := Scheme.Hom.pullbackSections_naturality i' ((Scheme.Modules.pullback a').obj F) ⊤
    k (Scheme.Hom.pullbackSections a' F ⊤ s)
  have hcomp : v.app ⊤ (Scheme.Hom.pullbackSections i F ⊤ s) =
      ((Scheme.Modules.pullback i').map k).app ⊤
        (((Scheme.Modules.pullbackComp i' a').inv.app F).app ⊤
          (((Scheme.Modules.pullbackCongr ha.symm).hom.app F).app ⊤
            (Scheme.Hom.pullbackSections i F ⊤ s))) := by
    simp only [v, Scheme.Modules.Hom.comp_app]
    rfl
  rw [hcomp, h1]
  have h2g := congrArg (fun x => ((Scheme.Modules.pullback i').map k).app ⊤ x) h2
  exact h2g.trans h3

/-- Auxiliary lemma for `fixedSourceObstructionChangeIdealIdealMap`: on a global section `ux`
representing `x`, the image section `k (pullback a' ux)` represents `m x`. -/
private lemma fixedSourceObstructionChangeIdealIdealMap_hWAux
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (E : TauCeti.SquareZeroExtension.{u} A R M) (m : M →ₗ[R] N) :
    let i := Spec.map (CommRingCat.ofHom E.π.toRingHom)
    let E' := E.pushout m
    let i' := Spec.map (CommRingCat.ofHom E'.π.toRingHom)
    let a' := Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom)
    ∀ (k : (Scheme.Modules.pullback a').obj i.ker.sheaf ⟶ i'.ker.sheaf),
      (∀ ux : Γ(i.ker.sheaf, ⊤),
        i'.ker.sheafι.app ⊤ (k.app ⊤ (Scheme.Hom.pullbackSections a' i.ker.sheaf ⊤ ux)) =
          a'.app ⊤ (i.ker.sheafι.app ⊤ ux)) →
      ∀ (x : M) (ux : Γ(i.ker.sheaf, ⊤)) (w₀ : Γ(i'.ker.sheaf, ⊤)),
        (Scheme.ΓSpecIso (CommRingCat.of E.Ring)).hom (i.ker.sheafι.app ⊤ ux) = E.ι x →
        (Scheme.ΓSpecIso (CommRingCat.of E'.Ring)).hom (i'.ker.sheafι.app ⊤ w₀) = E'.ι (m x) →
        k.app ⊤ (Scheme.Hom.pullbackSections a' i.ker.sheaf ⊤ ux) = w₀ := by
  intro i E' i' a' k hkval x ux w₀ hux1 hw₀1
  have hspec : (Scheme.ΓSpecIso (CommRingCat.of E'.Ring)).hom
      (Scheme.Modules.Hom.app i'.ker.sheafι ⊤
        (Scheme.Modules.Hom.app k ⊤ (Scheme.Hom.pullbackSections a' i.ker.sheaf ⊤ ux))) = E'.ι (m x) := by
    rw [hkval ux]
    have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (E.toPushout m).toRingHom)
    have hz : (Scheme.ΓSpecIso (CommRingCat.of E'.Ring)).hom ((a'.appTop).hom
        (Scheme.Modules.Hom.app i.ker.sheafι ⊤ ux)) =
        (E.toPushout m)
          ((Scheme.ΓSpecIso (CommRingCat.of E.Ring)).hom (Scheme.Modules.Hom.app i.ker.sheafι ⊤ ux)) :=
      congrFun (congrArg (fun t => t.hom) hnat) (Scheme.Modules.Hom.app i.ker.sheafι ⊤ ux)
    exact hz.trans (by rw [hux1]; exact E.toPushout_ι m x)
  apply Scheme.IdealSheafData.sheafι_app_injective i'.ker ⊤
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of E'.Ring)).hom).1
  rw [hspec, hw₀1]

/-- Auxiliary lemma for `fixedSourceObstructionChangeIdealIdealMap`: undoing `eM.hom` on
the global section representing `x`. -/
private lemma fixedSourceObstructionChangeIdealIdealMap_hxAux
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M : Type u} [AddCommGroup M] [Module R M]
    (E : TauCeti.SquareZeroExtension.{u} A R M)
    (eM : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom E.π.toRingHom))).obj
        (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf ≅
      tilde (ModuleCat.of (CommRingCat.of R) M)) :
    let i := Spec.map (CommRingCat.ofHom E.π.toRingHom)
    ∀ (x : M) (ux : Γ(i.ker.sheaf, ⊤)),
      eM.hom.app ⊤ (Scheme.Hom.pullbackSections i i.ker.sheaf ⊤ ux) =
        tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) M) ⊤ x →
      eM.inv.app ⊤ (tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) M) ⊤ x) =
        Scheme.Hom.pullbackSections i i.ker.sheaf ⊤ ux := by
  intro i x ux hux2
  have h := congrArg (fun t => Scheme.Modules.Hom.app t ⊤
    (Scheme.Hom.pullbackSections i i.ker.sheaf ⊤ ux)) eM.hom_inv_id
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at h
  have h2 : Scheme.Modules.Hom.app eM.inv ⊤ (Scheme.Modules.Hom.app eM.hom ⊤
      (Scheme.Hom.pullbackSections i i.ker.sheaf ⊤ ux)) =
      Scheme.Hom.pullbackSections i i.ker.sheaf ⊤ ux := h
  rw [hux2] at h2
  exact h2

set_option backward.isDefEq.respectTransparency false in
/-- `tilde.map` sends the canonical global section map `toOpen` to `toOpen` after
applying the underlying linear map. -/
private lemma fixedSourceObstructionChangeIdealIdealMap_tildeMapToOpen
    {R : CommRingCat.{u}} {M N : ModuleCat.{u} R} (f : M ⟶ N) (x : M) :
    Scheme.Modules.Hom.app (AlgebraicGeometry.tilde.map f)
        (⊤ : (Spec R).Opens) (AlgebraicGeometry.tilde.toOpen M ⊤ x) =
      AlgebraicGeometry.tilde.toOpen N ⊤ (f x) := by
  have hfun : Scheme.Modules.Hom.app (AlgebraicGeometry.tilde.map f)
        (⊤ : (Spec R).Opens) (AlgebraicGeometry.tilde.toOpen M ⊤ x) =
      ((AlgebraicGeometry.modulesSpecToSheaf.map (AlgebraicGeometry.tilde.map f)).hom.app
        (op (⊤ : (Spec R).Opens))) (AlgebraicGeometry.tilde.toOpen M ⊤ x) := rfl
  rw [hfun]
  have h := congrArg (fun t : M ⟶
      (AlgebraicGeometry.modulesSpecToSheaf.obj (AlgebraicGeometry.tilde N)).presheaf.obj
        (op (⊤ : (Spec R).Opens)) => (CategoryTheory.ConcreteCategory.hom t) x)
    (AlgebraicGeometry.tilde.toOpen_map_app (R := R) f (⊤ : (Spec R).Opens))
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- A morphism between tilde modules which matches the induced map on `toOpen` global
sections is the tilde map of the underlying linear map. -/
private lemma fixedSourceObstructionChangeIdealIdealMap_tildeEq
    {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    (f : AlgebraicGeometry.tilde M ⟶ AlgebraicGeometry.tilde N)
    (g : M ⟶ N)
    (h : ∀ x : M,
      Scheme.Modules.Hom.app f (⊤ : (Spec R).Opens)
          (AlgebraicGeometry.tilde.toOpen M ⊤ x) =
        AlgebraicGeometry.tilde.toOpen N ⊤ (g x)) :
    f = AlgebraicGeometry.tilde.map g := by
  apply ((AlgebraicGeometry.tilde.adjunction (R := R)).homEquiv _ _).injective
  ext x
  have h1 := Stacks.Deformation.Artin.SectionsSheaf.tilde_adjunction_homEquiv_apply
    (R := R) f x
  have h2 := Stacks.Deformation.Artin.SectionsSheaf.tilde_adjunction_homEquiv_apply
    (R := R) (AlgebraicGeometry.tilde.map g) x
  have hfv : Scheme.Modules.Hom.app f (⊤ : (Spec R).Opens)
        (AlgebraicGeometry.tilde.toOpen M ⊤ x) =
      f.val.app (op (⊤ : (Spec R).Opens))
        ((AlgebraicGeometry.tilde.toOpen M ⊤).hom x) :=
    Scheme.Modules.Hom.app_apply f (⊤ : (Spec R).Opens) _
  have hgv : (AlgebraicGeometry.tilde.map g).val.app (op (⊤ : (Spec R).Opens))
        ((AlgebraicGeometry.tilde.toOpen M ⊤).hom x) =
      AlgebraicGeometry.tilde.toOpen N ⊤ (g x) := by
    rw [← Scheme.Modules.Hom.app_apply (AlgebraicGeometry.tilde.map g)
      (⊤ : (Spec R).Opens)]
    exact fixedSourceObstructionChangeIdealIdealMap_tildeMapToOpen (R := R) g x
  exact h1.trans ((hfv.symm.trans (h x)).trans (hgv.symm.trans h2.symm))

set_option backward.isDefEq.respectTransparency false in
private lemma fixedSourceObstructionChangeIdealIdealMap_homAppCompTriple
    {X : Scheme.{u}} {A B C D : X.Modules}
    (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) (U : X.Opens) (x : Γ(A, U)) :
    Scheme.Modules.Hom.app (f ≫ g ≫ h) U x =
      Scheme.Modules.Hom.app h U
        (Scheme.Modules.Hom.app g U (Scheme.Modules.Hom.app f U x)) := by
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app]
  simp only [CategoryTheory.ConcreteCategory.comp_apply]

private lemma fixedSourceObstructionChangeIdealIdealMap_applyThree
    {A B C D : Type*} (f : A → B) (g : B → C) (h : C → D)
    (z : A) (a' : B) (b' : C) (c' : D)
    (hf : f z = a') (hg : g a' = b') (hh : h b' = c') :
    h (g (f z)) = c' := by
  rw [hf, hg, hh]

private lemma fixedSourceObstructionChangeIdealIdealMap_isoCancel
    {X : Scheme.{u}} {A B C : X.Modules} (e : A ≅ B) (f : A ⟶ C) (u : B ⟶ C)
    (h : e.inv ≫ f = u) :
    f = e.hom ≫ u := by
  calc
    f = (e.hom ≫ e.inv) ≫ f := by rw [Iso.hom_inv_id, Category.id_comp]
    _ = e.hom ≫ (e.inv ≫ f) := Category.assoc e.hom e.inv f
    _ = e.hom ≫ u := by rw [h]

set_option backward.isDefEq.respectTransparency false in
private lemma fixedSourceObstructionChangeIdealIdealMap_hL_generic
    {R : CommRingCat.{u}} {T' T'' : Scheme.{u}}
    {M N : ModuleCat.{u} R} (m : M ⟶ N)
    (i : Spec R ⟶ T') (i' : Spec R ⟶ T'') (a' : T'' ⟶ T')
    (ha : i' ≫ a' = i)
    (eM : (Scheme.Modules.pullback i).obj i.ker.sheaf ≅
      AlgebraicGeometry.tilde M)
    (eN : (Scheme.Modules.pullback i').obj i'.ker.sheaf ≅
      AlgebraicGeometry.tilde N)
    (k : (Scheme.Modules.pullback a').obj i.ker.sheaf ⟶ i'.ker.sheaf)
    (hMsec : ∀ x : M, ∃ ux : Γ(i.ker.sheaf, ⊤),
      ∃ w₀ : Γ(i'.ker.sheaf, ⊤),
        Scheme.Modules.Hom.app eM.inv (⊤ : (Spec R).Opens)
            (AlgebraicGeometry.tilde.toOpen M ⊤ x) =
          Scheme.Hom.pullbackSections i i.ker.sheaf ⊤ ux ∧
        Scheme.Modules.Hom.app k ⊤
            (Scheme.Hom.pullbackSections a' i.ker.sheaf ⊤ ux) = w₀ ∧
        Scheme.Modules.Hom.app eN.hom (⊤ : (Spec R).Opens)
            (Scheme.Hom.pullbackSections i' i'.ker.sheaf ⊤ w₀) =
          AlgebraicGeometry.tilde.toOpen N ⊤ (m x)) :
    ∀ x : M,
      Scheme.Modules.Hom.app
        (eM.inv ≫
          ((Scheme.Modules.pullbackCongr ha.symm).hom.app i.ker.sheaf ≫
            (Scheme.Modules.pullbackComp i' a').inv.app i.ker.sheaf ≫
            (Scheme.Modules.pullback i').map k) ≫
          eN.hom)
        (⊤ : (Spec R).Opens) (AlgebraicGeometry.tilde.toOpen M ⊤ x) =
      AlgebraicGeometry.tilde.toOpen N ⊤ (m x) := by
  intro x
  obtain ⟨ux, w₀, hx', hw, hwN⟩ := hMsec x
  have hv : Scheme.Modules.Hom.app
      ((Scheme.Modules.pullbackCongr ha.symm).hom.app i.ker.sheaf ≫
        (Scheme.Modules.pullbackComp i' a').inv.app i.ker.sheaf ≫
        (Scheme.Modules.pullback i').map k)
      (⊤ : (Spec R).Opens)
      (Scheme.Hom.pullbackSections i i.ker.sheaf ⊤ ux) =
      Scheme.Hom.pullbackSections i' i'.ker.sheaf ⊤
        (Scheme.Modules.Hom.app k ⊤
          (Scheme.Hom.pullbackSections a' i.ker.sheaf ⊤ ux)) :=
    fixedSourceObstructionChangeIdealIdealMap_vAux' i i' a' ha
      i.ker.sheaf i'.ker.sheaf k ux
  have hN' : Scheme.Modules.Hom.app eN.hom (⊤ : (Spec R).Opens)
      (Scheme.Hom.pullbackSections i' i'.ker.sheaf ⊤
        (Scheme.Modules.Hom.app k ⊤
          (Scheme.Hom.pullbackSections a' i.ker.sheaf ⊤ ux))) =
      AlgebraicGeometry.tilde.toOpen N ⊤ (m x) := by
    refine (congrArg (fun t => Scheme.Modules.Hom.app eN.hom
      (⊤ : (Spec R).Opens)
      (Scheme.Hom.pullbackSections i' i'.ker.sheaf ⊤ t)) ?_).trans hwN
    exact hw
  exact (fixedSourceObstructionChangeIdealIdealMap_homAppCompTriple
      eM.inv
      ((Scheme.Modules.pullbackCongr ha.symm).hom.app i.ker.sheaf ≫
        (Scheme.Modules.pullbackComp i' a').inv.app i.ker.sheaf ≫
        (Scheme.Modules.pullback i').map k)
      eN.hom (⊤ : (Spec R).Opens)
      (AlgebraicGeometry.tilde.toOpen M ⊤ x)).trans
    (fixedSourceObstructionChangeIdealIdealMap_applyThree
      (fun s => Scheme.Modules.Hom.app eM.inv (⊤ : (Spec R).Opens) s)
      (fun s => Scheme.Modules.Hom.app
        ((Scheme.Modules.pullbackCongr ha.symm).hom.app i.ker.sheaf ≫
          (Scheme.Modules.pullbackComp i' a').inv.app i.ker.sheaf ≫
          (Scheme.Modules.pullback i').map k)
        (⊤ : (Spec R).Opens) s)
      (fun s => Scheme.Modules.Hom.app eN.hom (⊤ : (Spec R).Opens) s)
      (AlgebraicGeometry.tilde.toOpen M ⊤ x)
      (Scheme.Hom.pullbackSections i i.ker.sheaf ⊤ ux)
      (Scheme.Hom.pullbackSections i' i'.ker.sheaf ⊤
        (Scheme.Modules.Hom.app k ⊤
          (Scheme.Hom.pullbackSections a' i.ker.sheaf ⊤ ux)))
      (AlgebraicGeometry.tilde.toOpen N ⊤ (m x))
      hx' hv hN')

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency false in
/-- Auxiliary lemma for `fixedSourceObstructionChangeIdealIdealMap`: the module identity for
the composite `v`, proved by comparing on global sections of `tilde M`. -/
private lemma fixedSourceObstructionChangeIdealIdealMap_sections
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (E : TauCeti.SquareZeroExtension.{u} A R M) (m : M →ₗ[R] N)
    (ha : (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)) ≫
        (Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom)) =
      (Spec.map (CommRingCat.ofHom E.π.toRingHom)))
    (eM : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom E.π.toRingHom))).obj
        (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf ≅
      tilde (ModuleCat.of (CommRingCat.of R) M))
    (eN : (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom))).obj
        (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheaf ≅
      tilde (ModuleCat.of (CommRingCat.of R) N))
    (hM : ∀ x : M, ∃ u : Γ((Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf, ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of E.Ring)).hom
          ((Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheafι.app ⊤ u) = E.ι x ∧
      eM.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction
            (Spec.map (CommRingCat.ofHom E.π.toRingHom))).unit.app
            (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf).app ⊤ u) =
        tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) M) ⊤ x)
    (hN : ∀ y : N, ∃ u : Γ((Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheaf, ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of (E.pushout m).Ring)).hom
          ((Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheafι.app ⊤ u) =
        (E.pushout m).ι y ∧
      eN.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction
            (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom))).unit.app
            (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheaf).app ⊤ u) =
        tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) N) ⊤ y) :
    ∀ (k : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom))).obj (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf ⟶ (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheaf),
      k ≫ (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheafι = (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.pullbackSheafHom (Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom)) ≫ ((Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.comap (Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom))).sheafι →
      (∀ ux : Γ((Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf, ⊤),
        (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheafι.app ⊤ (k.app ⊤ (Scheme.Hom.pullbackSections (Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom)) (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf ⊤ ux)) =
          (Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom)).app ⊤ ((Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheafι.app ⊤ ux)) →
    ∀ x : M, ∃ ux : Γ((Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf, ⊤),
      ∃ w₀ : Γ((Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheaf, ⊤),
        Scheme.Modules.Hom.app eM.inv
            (⊤ : (Spec (CommRingCat.of R)).Opens)
            (tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) M) ⊤ x) =
          Scheme.Hom.pullbackSections
            (Spec.map (CommRingCat.ofHom E.π.toRingHom))
            (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf ⊤ ux ∧
        Scheme.Modules.Hom.app k ⊤
            (Scheme.Hom.pullbackSections
              (Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom))
              (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf ⊤ ux) = w₀ ∧
        Scheme.Modules.Hom.app eN.hom
            (⊤ : (Spec (CommRingCat.of R)).Opens)
            (Scheme.Hom.pullbackSections
              (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom))
              (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheaf ⊤ w₀) =
          tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) N) ⊤ (m x) := by
    intro k hk hkval x
    obtain ⟨ux, hux1, hux2⟩ := hM x
    obtain ⟨w₀, hw₀1, hw₀2⟩ := hN (m x)
    have hw₀2' : Scheme.Modules.Hom.app eN.hom
        (⊤ : (Spec (CommRingCat.of R)).Opens)
        (Scheme.Hom.pullbackSections
          (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom))
          (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheaf ⊤ w₀) =
        tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) N) ⊤ (m x) := by
      rw [Scheme.Hom.pullbackSections_apply
        (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom))
        (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheaf ⊤ w₀]
      exact hw₀2
    have hux2' : Scheme.Modules.Hom.app eM.hom
        (⊤ : (Spec (CommRingCat.of R)).Opens)
        (Scheme.Hom.pullbackSections
          (Spec.map (CommRingCat.ofHom E.π.toRingHom))
          (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf ⊤ ux) =
        tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) M) ⊤ x := by
      rw [Scheme.Hom.pullbackSections_apply
        (Spec.map (CommRingCat.ofHom E.π.toRingHom))
        (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf ⊤ ux]
      exact hux2
    have hw : Scheme.Modules.Hom.app k ⊤
        (Scheme.Hom.pullbackSections
          (Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom))
          (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf ⊤ ux) = w₀ :=
      fixedSourceObstructionChangeIdealIdealMap_hWAux E m k hkval x ux w₀ hux1 hw₀1
    have hx' : Scheme.Modules.Hom.app eM.inv
        (⊤ : (Spec (CommRingCat.of R)).Opens)
        (tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) M) ⊤ x) =
        Scheme.Hom.pullbackSections
          (Spec.map (CommRingCat.ofHom E.π.toRingHom))
          (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf ⊤ ux :=
      fixedSourceObstructionChangeIdealIdealMap_hxAux E eM x ux hux2'
    exact ⟨ux, w₀, hx', hw, hw₀2'⟩

set_option backward.isDefEq.respectTransparency false in
private lemma fixedSourceObstructionChangeIdealIdealMap_core
    {R : CommRingCat.{u}} {T' T'' : Scheme.{u}}
    {M N : ModuleCat.{u} R} (m : M ⟶ N)
    (i : Spec R ⟶ T') (i' : Spec R ⟶ T'') (a' : T'' ⟶ T')
    (ha : i' ≫ a' = i)
    (eM : (Scheme.Modules.pullback i).obj i.ker.sheaf ≅
      AlgebraicGeometry.tilde M)
    (eN : (Scheme.Modules.pullback i').obj i'.ker.sheaf ≅
      AlgebraicGeometry.tilde N)
    (k : (Scheme.Modules.pullback a').obj i.ker.sheaf ⟶ i'.ker.sheaf)
    (hMsec : ∀ x : M, ∃ ux : Γ(i.ker.sheaf, ⊤),
      ∃ w₀ : Γ(i'.ker.sheaf, ⊤),
        Scheme.Modules.Hom.app eM.inv (⊤ : (Spec R).Opens)
            (AlgebraicGeometry.tilde.toOpen M ⊤ x) =
          Scheme.Hom.pullbackSections i i.ker.sheaf ⊤ ux ∧
        Scheme.Modules.Hom.app k ⊤
            (Scheme.Hom.pullbackSections a' i.ker.sheaf ⊤ ux) = w₀ ∧
        Scheme.Modules.Hom.app eN.hom (⊤ : (Spec R).Opens)
            (Scheme.Hom.pullbackSections i' i'.ker.sheaf ⊤ w₀) =
          AlgebraicGeometry.tilde.toOpen N ⊤ (m x)) :
    ((Scheme.Modules.pullbackCongr ha.symm).hom.app i.ker.sheaf ≫
        (Scheme.Modules.pullbackComp i' a').inv.app i.ker.sheaf ≫
        (Scheme.Modules.pullback i').map k) ≫ eN.hom =
      eM.hom ≫ AlgebraicGeometry.tilde.map m := by
  have hL := fixedSourceObstructionChangeIdealIdealMap_hL_generic
    m i i' a' ha eM eN k hMsec
  have hEq :
      eM.inv ≫
        ((Scheme.Modules.pullbackCongr ha.symm).hom.app i.ker.sheaf ≫
          (Scheme.Modules.pullbackComp i' a').inv.app i.ker.sheaf ≫
          (Scheme.Modules.pullback i').map k) ≫ eN.hom =
        AlgebraicGeometry.tilde.map m :=
    fixedSourceObstructionChangeIdealIdealMap_tildeEq
      (eM.inv ≫
        ((Scheme.Modules.pullbackCongr ha.symm).hom.app i.ker.sheaf ≫
          (Scheme.Modules.pullbackComp i' a').inv.app i.ker.sheaf ≫
          (Scheme.Modules.pullback i').map k) ≫ eN.hom)
      m hL
  exact fixedSourceObstructionChangeIdealIdealMap_isoCancel eM
    (((Scheme.Modules.pullbackCongr ha.symm).hom.app i.ker.sheaf ≫
        (Scheme.Modules.pullbackComp i' a').inv.app i.ker.sheaf ≫
        (Scheme.Modules.pullback i').map k) ≫ eN.hom)
    (AlgebraicGeometry.tilde.map m) hEq

set_option backward.isDefEq.respectTransparency false in
/-- Auxiliary lemma for `fixedSourceObstructionChangeIdealIdealMap`: the module identity for
the composite `v`, proved by comparing on global sections of `tilde M`. -/
private lemma fixedSourceObstructionChangeIdealIdealMap_moduleAux
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (E : TauCeti.SquareZeroExtension.{u} A R M) (m : M →ₗ[R] N)
    (ha : (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)) ≫
        (Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom)) =
      (Spec.map (CommRingCat.ofHom E.π.toRingHom)))
    (eM : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom E.π.toRingHom))).obj
        (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf ≅
      tilde (ModuleCat.of (CommRingCat.of R) M))
    (eN : (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom))).obj
        (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheaf ≅
      tilde (ModuleCat.of (CommRingCat.of R) N))
    (hM : ∀ x : M, ∃ u : Γ((Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf, ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of E.Ring)).hom
          ((Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheafι.app ⊤ u) = E.ι x ∧
      eM.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction
            (Spec.map (CommRingCat.ofHom E.π.toRingHom))).unit.app
            (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf).app ⊤ u) =
        tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) M) ⊤ x)
    (hN : ∀ y : N, ∃ u : Γ((Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheaf, ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of (E.pushout m).Ring)).hom
          ((Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheafι.app ⊤ u) =
        (E.pushout m).ι y ∧
      eN.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction
            (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom))).unit.app
            (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheaf).app ⊤ u) =
        tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) N) ⊤ y) :
    ∀ (k : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom))).obj (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf ⟶ (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheaf),
      k ≫ (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheafι = (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.pullbackSheafHom (Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom)) ≫ ((Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.comap (Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom))).sheafι →
      (∀ ux : Γ((Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf, ⊤),
        (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheafι.app ⊤ (k.app ⊤ (Scheme.Hom.pullbackSections (Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom)) (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf ⊤ ux)) =
          (Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom)).app ⊤ ((Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheafι.app ⊤ ux)) →
      ((Scheme.Modules.pullbackCongr ha.symm).hom.app (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf ≫
          (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)) (Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom))).inv.app (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf ≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom))).map k) ≫ eN.hom =
        eM.hom ≫ tilde.map (ModuleCat.ofHom m) := by
  intro k hk hkval
  have hMsec := fixedSourceObstructionChangeIdealIdealMap_sections
    E m ha eM eN hM hN k hk hkval
  exact fixedSourceObstructionChangeIdealIdealMap_core
    (R := CommRingCat.of R)
    (T' := Spec (CommRingCat.of E.Ring))
    (T'' := Spec (CommRingCat.of (E.pushout m).Ring))
    (M := ModuleCat.of (CommRingCat.of R) M)
    (N := ModuleCat.of (CommRingCat.of R) N)
    (m := ModuleCat.ofHom m)
    (i := Spec.map (CommRingCat.ofHom E.π.toRingHom))
    (i' := Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom))
    (a' := Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom))
    (ha := ha) (eM := eM) (eN := eN) (k := k) (hMsec := hMsec)
/-- The pushout of a square-zero extension induces a map of kernel ideal sheaves over the
special fibre, and under the given module-sheaf identifications this map is the module map
on associated sheaves. -/
@[blueprint "fixed_source_obstruction_change_ideal_ideal_map"]
theorem fixedSourceObstructionChangeIdealIdealMap
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (E : TauCeti.SquareZeroExtension.{u} A R M) (m : M →ₗ[R] N)
    (ha : (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)) ≫
        (Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom)) =
      (Spec.map (CommRingCat.ofHom E.π.toRingHom)))
    (eM : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom E.π.toRingHom))).obj
        (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf ≅
      tilde (ModuleCat.of (CommRingCat.of R) M))
    (eN : (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom))).obj
        (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheaf ≅
      tilde (ModuleCat.of (CommRingCat.of R) N))
    (hM : ∀ x : M, ∃ u : Γ((Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf, ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of E.Ring)).hom
          ((Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheafι.app ⊤ u) = E.ι x ∧
      eM.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction
            (Spec.map (CommRingCat.ofHom E.π.toRingHom))).unit.app
            (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf).app ⊤ u) =
        tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) M) ⊤ x)
    (hN : ∀ y : N, ∃ u : Γ((Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheaf, ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of (E.pushout m).Ring)).hom
          ((Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheafι.app ⊤ u) =
        (E.pushout m).ι y ∧
      eN.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction
            (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom))).unit.app
            (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheaf).app ⊤ u) =
        tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) N) ⊤ y) :
    let i := Spec.map (CommRingCat.ofHom E.π.toRingHom)
    let E' := E.pushout m
    let i' := Spec.map (CommRingCat.ofHom E'.π.toRingHom)
    let a' := Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom)
    ∃ k : (Scheme.Modules.pullback a').obj i.ker.sheaf ⟶ i'.ker.sheaf,
      k ≫ i'.ker.sheafι = i.ker.pullbackSheafHom a' ≫ (i.ker.comap a').sheafι ∧
      ((Scheme.Modules.pullbackCongr ha.symm).hom.app i.ker.sheaf ≫
          (Scheme.Modules.pullbackComp i' a').inv.app i.ker.sheaf ≫
          (Scheme.Modules.pullback i').map k) ≫ eN.hom =
        eM.hom ≫ tilde.map (ModuleCat.ofHom m) := by
  dsimp only
  obtain ⟨k, hk, hkval⟩ := fixedSourceObstructionChangeIdealIdealMap_kAux E m ha
  exact ⟨k, hk, fixedSourceObstructionChangeIdealIdealMap_moduleAux E m ha eM eN hM hN k hk hkval⟩

end HodgeAtoms.Stack
