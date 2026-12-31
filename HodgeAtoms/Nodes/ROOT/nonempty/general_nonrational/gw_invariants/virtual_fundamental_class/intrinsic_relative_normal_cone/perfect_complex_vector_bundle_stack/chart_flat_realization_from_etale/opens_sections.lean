module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import TauCeti.AlgebraicGeometry.Sites.Big.SmallZariski

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.SheafOfModules

namespace HodgeAtoms.Stack

universe w v u

/-- Sections of the flat realization of a quasi-coherent sheaf over a point of the slice whose base
is an open of the scheme: they are the sections of the sheaf over that open, compatibly with
addition, scalars, restriction and maps of sheaves. -/
theorem exists_flatSlice_opensSections
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{v, u})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (Y : AsSmall.{w} F.CoGrothendieck) :
    let D := flatSlice_vectorModuleRealizationBundle F site Y
    let V := ((AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _).obj Y).base.left
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let p : Over Y ⥤ Over V := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj Y)
    let m : QuasicoherentSheaf V ⥤ V.Modules := (SheafOfModules.isQuasicoherent V.ringCatSheaf).ι
    ∃ e : ∀ {U : V.Opens} {B : Over Y} (_ : Over.mk U.ι ≅ p.obj B) (M : QuasicoherentSheaf V),
        Γ(m.obj M, U) ≃+ (D.functor.obj M).val.obj (op B),
      (∀ {U : V.Opens} {B : Over Y} (ε : Over.mk U.ι ≅ p.obj B) {M N : QuasicoherentSheaf V}
        (φ : M ⟶ N) (s : Γ(m.obj M, U)),
        (D.functor.map φ).val.app (op B) (e ε M s) = e ε N ((m.map φ).app U s)) ∧
      (∀ {U U' : V.Opens} {B B' : Over Y} (ε : Over.mk U.ι ≅ p.obj B)
        (ε' : Over.mk U'.ι ≅ p.obj B') (h : U' ≤ U) (k : B' ⟶ B)
        (_ : (Over.homMk (V.homOfLE h) (by simp) : Over.mk U'.ι ⟶ Over.mk U.ι) ≫ ε.hom =
          ε'.hom ≫ p.map k) (M : QuasicoherentSheaf V) (s : Γ(m.obj M, U)),
        (D.functor.obj M).val.map k.op (e ε M s) =
          e ε' M ((m.obj M).presheaf.map (homOfLE h).op s)) ∧
      (∀ {U : V.Opens} {B : Over Y} (ε : Over.mk U.ι ≅ p.obj B) (M : QuasicoherentSheaf V)
        (a : (ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over Y)).obj.obj (op B))
        (r : Γ(V, U)) (s : Γ(m.obj M, U)),
        (Scheme.bigRingCatSheaf V).obj.map ε.hom.op (D.ringIso.hom.app (op B) a).down =
          (U.ι.appLE U ⊤ (by simp)).hom r →
        e ε M (r • s) = a • e ε M s) := by
  intro D V Q p m
  let c (M : QuasicoherentSheaf V) (B : Over Y) :
      (D.functor.obj M).val.obj (op B) ≃+ ULift ((m.obj M).bigPresheaf.obj (op (p.obj B))) :=
    ((D.comparison.app M).app (op B)).addCommGroupIsoToAddEquiv
  let t (M : QuasicoherentSheaf V) {T T' : Over V} (ε : T ≅ T') :
      (m.obj M).bigPresheaf.obj (op T') ≃+ (m.obj M).bigPresheaf.obj (op T) :=
    (((PresheafOfModules.toPresheaf _).obj (m.obj M).bigPresheaf).mapIso ε.op).addCommGroupIsoToAddEquiv
  let e : ∀ {U : V.Opens} {B : Over Y} (_ : Over.mk U.ι ≅ p.obj B) (M : QuasicoherentSheaf V),
      Γ(m.obj M, U) ≃+ (D.functor.obj M).val.obj (op B) := fun {U B} ε M =>
    ((m.obj M).bigPresheafOpensAddEquiv U).trans
      ((t M ε).symm.trans (AddEquiv.ulift.symm.trans (c M B).symm))
  have he : ∀ {U : V.Opens} {B : Over Y} (ε : Over.mk U.ι ≅ p.obj B) (M : QuasicoherentSheaf V)
      (s : Γ(m.obj M, U)), t M ε (c M B (e ε M s)).down = (m.obj M).bigPresheafOpensAddEquiv U s := by
    intro U B ε M s
    have h1 : c M B (e ε M s) = ULift.up ((t M ε).symm ((m.obj M).bigPresheafOpensAddEquiv U s)) :=
      (c M B).apply_symm_apply _
    rw [h1]
    exact (t M ε).apply_symm_apply _
  have hinj : ∀ {U : V.Opens} {B : Over Y} (ε : Over.mk U.ι ≅ p.obj B) (M : QuasicoherentSheaf V)
      (x y : (D.functor.obj M).val.obj (op B)),
      t M ε (c M B x).down = t M ε (c M B y).down → x = y := by
    intro U B ε M x y h
    exact (c M B).injective (ULift.ext ((t M ε).injective h))
  refine ⟨e, ?_, ?_, ?_⟩
  · intro U B ε M N φ s
    apply hinj ε N
    rw [he]
    have h1 : c N B ((D.functor.map φ).val.app (op B) (e ε M s)) =
        ULift.up (((Scheme.bigPresheafFunctor V).map (m.map φ)).app (op (p.obj B))
          (c M B (e ε M s)).down) :=
      ConcreteCategory.congr_hom (congrArg (fun g => g.app (op B)) (D.comparison.hom.naturality φ))
        (e ε M s)
    have h2 : ∀ z : (m.obj M).bigPresheaf.obj (op (p.obj B)),
        t N ε (((Scheme.bigPresheafFunctor V).map (m.map φ)).app (op (p.obj B)) z) =
          ((Scheme.bigPresheafFunctor V).map (m.map φ)).app (op (Over.mk U.ι)) (t M ε z) := fun z =>
      (PresheafOfModules.naturality_apply ((Scheme.bigPresheafFunctor V).map (m.map φ))
        ε.hom.op z).symm
    refine (congrArg (fun y => t N ε y.down) h1).trans ((h2 _).trans ?_)
    refine (congrArg (((Scheme.bigPresheafFunctor V).map (m.map φ)).app (op (Over.mk U.ι)))
      (he ε M s)).trans ?_
    exact Scheme.Modules.bigPresheafOpensAddEquiv_naturality (m.map φ) U s
  · intro U U' B B' ε ε' h k hk M s
    apply hinj ε' M
    rw [he]
    have h1 : c M B' ((D.functor.obj M).val.map k.op (e ε M s)) =
        ULift.up ((m.obj M).bigPresheaf.map (p.map k).op (c M B (e ε M s)).down) :=
      ConcreteCategory.congr_hom ((D.comparison.hom.app M).naturality k.op) (e ε M s)
    let G := (PresheafOfModules.toPresheaf _).obj (m.obj M).bigPresheaf
    have h2 : ∀ z : G.obj (op (p.obj B)),
        G.map ε'.hom.op (G.map (p.map k).op z) =
          G.map (Over.homMk (V.homOfLE h) (by simp) : Over.mk U'.ι ⟶ Over.mk U.ι).op
            (G.map ε.hom.op z) := by
      intro z
      have e1 := ConcreteCategory.congr_hom (G.map_comp (p.map k).op ε'.hom.op) z
      have e2 := ConcreteCategory.congr_hom (G.map_comp ε.hom.op
        (Over.homMk (V.homOfLE h) (by simp) : Over.mk U'.ι ⟶ Over.mk U.ι).op) z
      refine e1.symm.trans (Eq.trans ?_ e2)
      exact congrArg (fun g => G.map (Quiver.Hom.op g) z) hk.symm
    refine (congrArg (fun y => t M ε' y.down) h1).trans ((h2 _).trans ?_)
    refine (congrArg (G.map (Over.homMk (V.homOfLE h) (by simp) :
      Over.mk U'.ι ⟶ Over.mk U.ι).op) (he ε M s)).trans ?_
    exact Scheme.Modules.bigPresheaf_map_bigPresheafOpensAddEquiv (m.obj M) h s
  · intro U B ε M a r s h
    apply hinj ε M
    rw [he]
    have h1 := D.comparison_smul M (op B) a (e ε M s)
    have h2 := PresheafOfModules.map_smul (m.obj M).bigPresheaf ε.hom.op
      (D.ringIso.hom.app (op B) a).down (c M B (e ε M s)).down
    refine Eq.trans ?_ (congrArg (fun y : ULift ((m.obj M).bigPresheaf.obj (op (p.obj B))) =>
      t M ε y.down) h1).symm
    refine Eq.trans ?_ h2.symm
    rw [Scheme.Modules.bigPresheafOpensAddEquiv_smul]
    exact congrArg₂ (fun (x : (Scheme.bigRingCatSheaf V).obj.obj (op (Over.mk U.ι)))
      (y : (m.obj M).bigPresheaf.obj (op (Over.mk U.ι))) => x • y) h.symm (he ε M s).symm

end HodgeAtoms.Stack
