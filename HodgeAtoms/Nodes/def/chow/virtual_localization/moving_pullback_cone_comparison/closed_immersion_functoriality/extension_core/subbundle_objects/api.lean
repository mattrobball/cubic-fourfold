module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.subbundle_lift.api
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.subbundle_map
import all HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.subbundle_map.api
import all HodgeAtoms.Nodes.def.bundle_geometry_total_stack_geography
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.def.section_elements_precomp.api
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "Sec[" E "]" => (E).carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat

private theorem coneSpecialization_fullOver {W : StackInGroupoids.{u}}
    {M : SchPseudofunctor.{u}} (P : M ⟶ W.toSchPseudofunctor)
    (A : StackFiniteLocallyFreeModule W) (s : ((map P).op ⋙ Sec[A]).sections)
    (hr : (sectionElementsPrecomp (map P).op (Sec[A]) s).IsEquivalence) :
    (map P).Faithful ∧
    ∀ (x y : M.CoGrothendieck) (t : (map P).obj x ⟶ (map P).obj y),
      (Sec[A]).map t.op (s.1 (op y)) = s.1 (op x) →
      ∃ g : x ⟶ y, (map P).map g = t := by
  rw [sectionElementsPrecomp_def] at hr
  let F : M.CoGrothendieckᵒᵖ ⥤ (Sec[A]).Elements :=
    { obj := fun y => (Sec[A]).elementsMk ((map P).op.obj y) (s.1 y)
      map := fun f => Functor.Elements.homMk ((map P).op.map f) (s.2 f) }
  have : F.IsEquivalence := hr
  constructor
  · constructor
    intro x y f g e
    have he : F.map f.op = F.map g.op := by
      ext1
      exact congrArg Quiver.Hom.op e
    exact Quiver.Hom.op_inj (F.map_injective he)
  · intro x y t ht
    let l : F.obj (op y) ⟶ F.obj (op x) := Functor.Elements.homMk t.op ht
    obtain ⟨g, hg⟩ := F.map_surjective l
    exact ⟨g.unop, congrArg (fun m => m.hom.unop) hg⟩

private theorem coneSpecialization_bundleCoord {W : StackInGroupoids.{u}}
    {hW : IsDeligneMumford W} {r : ℕ} {A : StackFiniteLocallyFreeModule W}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W hW r A)
    (T : Scheme.{u}) (z : W.toSchPseudofunctor.obj ⟨op T⟩)
    (a : (Sec[A]).obj (op ⟨T,z⟩)) :
    ∃ y : V.total.toSchPseudofunctor.obj ⟨op T⟩,
      (V.proj.app ⟨op T⟩).toFunctor.obj y = z ∧
      HEq (V.universal.1 (op ⟨T,y⟩)) a := by
  obtain ⟨v,-,hv⟩ := bundleUniversal_reparametrize V
  obtain ⟨w,hw⟩ := (v.app (op ⟨T,z⟩)).toEquiv.surjective a
  let y : V.total.toSchPseudofunctor.obj ⟨op T⟩ := ⟨z, ULift.up (Discrete.mk w)⟩
  refine ⟨y,rfl,heq_of_eq ?_⟩
  exact (hv ⟨T,y⟩).symm.trans hw

private theorem coneSpecialization_totalLift {W : StackInGroupoids.{u}}
    {M N : SchPseudofunctor.{u}} (P : M ⟶ W.toSchPseudofunctor)
    (R : N ⟶ W.toSchPseudofunctor) (b : M ⟶ N) (hb : b ≫ R = P)
    (Q U A : StackFiniteLocallyFreeModule W)
    (j : U.carrier ⟶ A.carrier) (p : A.carrier ⟶ Q.carrier)
    (h : j ≫ p = 0) (hs : Limits.IsLimit (Limits.KernelFork.ofι j h))
    (surj : ∀ x : W.toSchPseudofunctor.CoGrothendieck, IsAffine x.base →
      Function.Surjective (p.val.app (op x)))
    (s : ((map P).op ⋙ Sec[A]).sections) (t : ((map R).op ⋙ Sec[Q]).sections)
    (hsr : (sectionElementsPrecomp (map P).op (Sec[A]) s).IsEquivalence)
    (htr : (sectionElementsPrecomp (map R).op (Sec[Q]) t).IsEquivalence)
    (hc : ∀ T (z : W.toSchPseudofunctor.obj ⟨op T⟩) (a : (Sec[A]).obj (op ⟨T,z⟩)),
      ∃ y : M.obj ⟨op T⟩, (P.app ⟨op T⟩).toFunctor.obj y = z ∧ HEq (s.1 (op ⟨T,y⟩)) a)
    (hp : ∀ x, HEq (t.1 (op ((map b).obj x)))
      (p.val.app (op ((map P).obj x)) (s.1 (op x))))
    {S T : Scheme.{u}} [IsAffine S] [IsAffine T] (x : M.obj ⟨op S⟩) (d : N.obj ⟨op T⟩)
    (f : (map b).obj ⟨S,x⟩ ⟶ ⟨T,d⟩) (hf : AlgebraicGeometry.IsClosedImmersion f.base) :
    ∃ (y : M.obj ⟨op T⟩) (g : (⟨S,x⟩ : M.CoGrothendieck) ⟶ ⟨T,y⟩)
      (k : (map b).obj ⟨T,y⟩ ⟶ ⟨T,d⟩),
      g.base = f.base ∧ k.base = 𝟙 T ∧ (map b).map g ≫ k = f := by
  subst P
  obtain ⟨-,fullV⟩ := coneSpecialization_fullOver (b ≫ R) A s hsr
  obtain ⟨faith,fullD⟩ := coneSpecialization_fullOver R Q t htr
  let X : M.CoGrothendieck := ⟨S,x⟩
  let D : N.CoGrothendieck := ⟨T,d⟩
  let l := (map R).map f
  have hx : IsAffine ((map R).obj ((map b).obj X)).base := ‹IsAffine S›
  have hd : IsAffine ((map R).obj D).base := ‹IsAffine T›
  have e : p.val.app (op ((map R).obj ((map b).obj X))) (s.1 (op X)) =
      Q.carrier.val.map l.op (t.1 (op D)) :=
    (eq_of_heq (hp X)).symm.trans (t.2 f.op).symm
  obtain ⟨v,hv,he⟩ := coneSpecialization_liftSections Q U A j p h hs surj
    (x := (map R).obj ((map b).obj X)) (y := (map R).obj D) l hf _ _ e
  obtain ⟨y,hy,hy'⟩ := hc T ((R.app ⟨op T⟩).toFunctor.obj d) v
  let Y : M.CoGrothendieck := ⟨T,y⟩
  let E : (map R).obj ((map b).obj Y) = (map R).obj D :=
    congrArg (fun z => (⟨T,z⟩ : W.toSchPseudofunctor.CoGrothendieck)) hy
  have hbase : (eqToHom E).base = 𝟙 T := by
    have aux (a c : W.toSchPseudofunctor.obj ⟨op T⟩) (e : a = c) :
        (eqToHom (congrArg (fun z => (⟨T,z⟩ : W.toSchPseudofunctor.CoGrothendieck)) e)).base = 𝟙 T := by
      subst c
      rfl
    exact aux _ _ hy
  have ev : (Sec[A]).map (eqToHom E).op v = s.1 (op Y) := by
    have aux {a c} (e : a = c) (u : (Sec[A]).obj (op a)) (w : (Sec[A]).obj (op c))
        (hw : HEq u w) : (Sec[A]).map (eqToHom e).op w = u := by
      subst c
      rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
      exact (eq_of_heq hw).symm
    exact aux E _ _ hy'
  obtain ⟨k,hk⟩ := fullD ((map b).obj Y) D (eqToHom E) (by
    change Q.carrier.val.map (eqToHom E).op (t.1 (op D)) = _
    rw [← hv, eq_of_heq (hp Y), ← ev]
    exact congrArg (fun m => m v) (p.val.naturality (eqToHom E).op).symm)
  obtain ⟨g,hg⟩ := fullV X Y (l ≫ eqToHom E.symm) (by
    rw [← ev]
    have ee : (eqToHom E).op ≫ (l ≫ eqToHom E.symm).op = l.op := by
      rw [← op_comp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hh := (Sec[A]).map_comp (eqToHom E).op (l ≫ eqToHom E.symm).op
    rw [ee] at hh
    refine (congrArg (fun m => m v) hh.symm).trans ?_
    exact he)
  have comm : (map R).map ((map b).map g) = (map (b ≫ R)).map g := by
    have hh := (Pseudofunctor.CoGrothendieck.mapCompIso b R).hom.naturality g
    change (map (b ≫ R)).map g ≫ eqToHom rfl = eqToHom rfl ≫ (map R).map ((map b).map g) at hh
    simpa using hh.symm
  have c : (map b).map g ≫ k = f := by
    apply (map R).map_injective
    rw [Functor.map_comp, comm, hg, hk, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have kb : k.base = 𝟙 T := (congrArg Pseudofunctor.CoGrothendieck.Hom.base hk).trans hbase
  refine ⟨y,g,k,?_,kb,c⟩
  have cg : g.base ≫ k.base = f.base := congrArg Pseudofunctor.CoGrothendieck.Hom.base c
  rw [kb] at cg
  exact (Category.comp_id g.base).symm.trans cg

/-- Lift an arrow into the quotient bundle over a closed immersion of affine schemes,
preserving its given identification on the closed subscheme. -/
theorem coneSpecialization_objectLift {W : StackInGroupoids.{u}} {hW : IsDeligneMumford W}
    {r n : ℕ} (Q U A : StackFiniteLocallyFreeModule W)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W hW n A)
    (D : AlgebraicVectorBundleTotalSpaceZeroSection W hW r Q)
    (j : U.carrier ⟶ A.carrier) (p : A.carrier ⟶ Q.carrier)
    (h : j ≫ p = 0) (hs : Limits.IsLimit (Limits.KernelFork.ofι j h))
    (b : StackInGroupoids.Hom V.total D.total)
    (hb : b.vcomp D.proj = V.proj)
    (hp : ∀ x, HEq (D.universal.1 (op ((map b).obj x)))
      (p.val.app (op ((map V.proj).obj x)) (V.universal.1 (op x))))
    (surj : ∀ x : W.toSchPseudofunctor.CoGrothendieck, IsAffine x.base →
      Function.Surjective (p.val.app (op x)))
    {S T : Scheme.{u}} [IsAffine S] [IsAffine T] (i : S ⟶ T)
    (hi : AlgebraicGeometry.IsClosedImmersion i)
    (x : V.total.toSchPseudofunctor.obj ⟨op S⟩) (d : D.total.toSchPseudofunctor.obj ⟨op T⟩)
    (f : (b.app ⟨op S⟩).toFunctor.obj x ⟶
      (D.total.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj d) :
    ∃ (y : V.total.toSchPseudofunctor.obj ⟨op T⟩)
      (g : x ⟶ (V.total.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj y)
      (k : (b.app ⟨op T⟩).toFunctor.obj y ⟶ d),
      (b.app ⟨op S⟩).toFunctor.map g ≫
        (b.naturality i.op.toLoc).hom.toNatTrans.app y ≫
        (D.total.toSchPseudofunctor.map i.op.toLoc).toFunctor.map k = f := by
  obtain ⟨y, ⟨l,g⟩,k,hl,hk,c⟩ := coneSpecialization_totalLift V.proj D.proj b hb
    Q U A j p h hs surj V.universal D.universal V.represents D.represents
    (coneSpecialization_bundleCoord V) hp x d ⟨i,f⟩ hi
  change l = i at hl
  subst l
  obtain ⟨k',rfl⟩ := exists_ι_map_of_base_eq_id k hk
  rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.comp_ι_map_eq] at c
  refine ⟨y,g,k',?_⟩
  rw [← Category.assoc]
  exact eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj c).2

end HodgeAtoms.Stack
