module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.zero_ideal_is_closed_res
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a finite locally free `O_X`-module `F` on the small étale site of a Deligne–Mumford stack
`X` and a section `s : O_X ⟶ F`, a scheme test `t : h_T ⟶ X`, and a closed subscheme
`J.subscheme` of `T` whose `S`-points are exactly the morphisms `f : S ⟶ T` for which the test
object determined by `t` and `f` satisfies the zero-locus object property `P`, the 2-fibre product
of the inclusion `P.ι` with `t` is represented by the algebraic space `h_{J.subscheme}`, whose
projection to `h_T` is representable by closed immersions of schemes. -/
@[blueprint "locally_free_section_zero_repdata"]
theorem locallyFreeSectionZero_repData
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (F : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hF : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) F)
    (s : 𝟙_ (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ⟶ F) :
    let R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
    let sDual : SheafOfModules.dual.{u + 1} F ⟶ SheafOfModules.unit.{u + 1} R :=
      (MonoidalClosed.pre s).app (𝟙_ (SheafOfModules.{u + 1} R)) ≫
        (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit.{u + 1} R)).hom
    let P : X.toSchPseudofunctor.ObjectProperty :=
      ⟨fun T x =>
        (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack T.as.unop).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism
            (projectiveBundlePoint (⟨T.as.unop, x⟩ : X.toSchPseudofunctor.CoGrothendieck))
            hX (schemeStack_isDeligneMumford T.as.unop))).map
          (Abelian.image.ι sDual) = 0⟩
    letI := (modulePullback_zero_isClosedUnderMapObj hX _ _ (Abelian.image.ι sDual) :
      P.IsClosedUnderMapObj)
    ∀ (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
      (J : T.IdealSheafData),
      P.IsClosedUnderIsomorphisms →
      (∀ (S : Scheme.{u}) (f : S ⟶ T),
        (∃ g : S ⟶ J.subscheme, g ≫ J.subschemeι = f) ↔
          P.prop ⟨op S⟩ ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk f)))) →
      ∃ R : SpaceRep P.ι t, MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R.toBase := by
  intro R sDual P T t J hIso hJ
  letI : P.IsClosedUnderMapObj :=
    modulePullback_zero_isClosedUnderMapObj hX _ _ (Abelian.image.ι sDual)
  -- the pullback object over `b` of a point `g : b ⟶ J.subscheme`
  let ptObj : ∀ (b : Scheme.{u}ᵒᵖ) (g : b.unop ⟶ J.subscheme),
      CategoricalPullback (P.ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    fun b g => ⟨(⟨(t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (g ≫ J.subschemeι))),
      (hJ b.unop (g ≫ J.subschemeι)).mp ⟨g, rfl⟩⟩ : P.Obj ⟨b⟩),
      ULift.up (Discrete.mk (g ≫ J.subschemeι)), Iso.refl _⟩
  let E : ∀ b : Scheme.{u}ᵒᵖ,
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj J.subscheme)).obj ⟨b⟩ ⥤
        CategoricalPullback (P.ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    fun b =>
      { obj := fun x => ptObj b x.down.as
        map := fun φ => eqToHom (congrArg (ptObj b) (Discrete.eq_of_hom φ))
        map_id := fun x => by simp
        map_comp := fun φ ψ => by simp [eqToHom_trans] }
  refine ⟨{ space := yoneda.obj J.subscheme,
             isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj _,
             equiv := E,
             isEquivalence := fun b => by
               have ptObj_snd : ∀ (b : Scheme.{u}ᵒᵖ) (g : b.unop ⟶ J.subscheme),
                   (ptObj b g).snd = ULift.up (Discrete.mk (g ≫ J.subschemeι)) := fun b g => rfl
               have ptObj_iso : ∀ (b : Scheme.{u}ᵒᵖ) (g : b.unop ⟶ J.subscheme),
                   (ptObj b g).iso = Iso.refl _ := fun b g => rfl
               have E_obj : ∀ (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
                     (yoneda.obj J.subscheme)).obj ⟨b⟩), (E b).obj x = ptObj b x.down.as :=
                 fun x => rfl
               have E_map : ∀ {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
                     (yoneda.obj J.subscheme)).obj ⟨b⟩} (φ : x ⟶ y),
                   (E b).map φ = eqToHom (congrArg (ptObj b) (Discrete.eq_of_hom φ)) :=
                 fun φ => rfl
               have hfaith : (E b).Faithful := ⟨fun {X Y} a a' _ => Discrete.hom_eq⟩
               have hfull : (E b).Full := by
                 refine ⟨fun {x y} k => ?_⟩
                 have hsnd : x.down.as ≫ J.subschemeι = y.down.as ≫ J.subschemeι :=
                   Pseudofunctor.ofPresheaf.eq_of_hom (M := ((E b).obj x).snd)
                     (N := ((E b).obj y).snd) k.snd
                 have hg : x.down.as = y.down.as := (cancel_mono J.subschemeι).mp hsnd
                 have hxy : x = y := ULift.ext (congrArg Discrete.mk hg)
                 subst hxy
                 refine ⟨Pseudofunctor.ofPresheaf.homMk hg, ?_⟩
                 have hφ : Pseudofunctor.ofPresheaf.homMk hg = 𝟙 x := Discrete.hom_eq
                 rw [hφ, CategoryTheory.Functor.map_id]
                 apply CategoricalPullback.hom_ext
                 · have hw : k.fst.hom = (t.app ⟨b⟩).toFunctor.map k.snd := by
                     have h : (P.ι.app ⟨b⟩).toFunctor.map k.fst ≫ 𝟙 _ =
                         𝟙 _ ≫ (t.app ⟨b⟩).toFunctor.map k.snd := k.w
                     simp only [Category.comp_id, Category.id_comp] at h
                     exact h
                   have hk2 : k.snd = 𝟙 _ := Discrete.hom_eq
                   apply ObjectProperty.hom_ext
                   rw [hw, hk2, CategoryTheory.Functor.map_id]
                   rfl
                 · exact Discrete.hom_eq
               have hess : (E b).EssSurj := by
                 obtain ⟨S, rfl⟩ : ∃ S : Scheme.{u}, op S = b := ⟨b.unop, rfl⟩
                 refine ⟨fun p => ?_⟩
                 let f : S ⟶ T := Pseudofunctor.ofPresheaf.objEquiv (op S) p.snd
                 have hobj : p.snd = ULift.up (Discrete.mk f) :=
                   (Pseudofunctor.ofPresheaf.objEquiv (op S)).injective rfl
                 have hpP' : P.prop ⟨op S⟩
                     ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk f))) := by
                   letI := hIso.isClosedUnderIsomorphisms ⟨op S⟩
                   exact (P.prop ⟨op S⟩).prop_of_iso
                     (p.iso ≪≫ eqToIso (congrArg (t.app ⟨op S⟩).toFunctor.obj hobj))
                     p.fst.property
                 obtain ⟨g, hg⟩ := (hJ S f).mpr hpP'
                 refine ⟨ULift.up (Discrete.mk g), ⟨?_⟩⟩
                 exact CategoricalPullback.mkIso
                   ((P.prop ⟨op S⟩).isoMk
                     ((eqToIso (congrArg (t.app ⟨op S⟩).toFunctor.obj
                        (congrArg (fun h : S ⟶ T => ULift.up (Discrete.mk h)) hg))) ≪≫
                       (eqToIso (congrArg (t.app ⟨op S⟩).toFunctor.obj hobj.symm)) ≪≫
                       p.iso.symm))
                   (eqToIso (by show (ptObj (op S) g).snd = p.snd; rw [ptObj_snd, hg, hobj]))
                   (by
                     have key : (P.ι.app ⟨op S⟩).toFunctor.map
                         (((P.prop ⟨op S⟩).isoMk
                           (X := ((E (op S)).obj (ULift.up (Discrete.mk g))).fst) (Y := p.fst)
                           ((eqToIso (congrArg (t.app ⟨op S⟩).toFunctor.obj
                              (congrArg (fun h : S ⟶ T => ULift.up (Discrete.mk h)) hg))) ≪≫
                             (eqToIso (congrArg (t.app ⟨op S⟩).toFunctor.obj hobj.symm)) ≪≫
                             p.iso.symm)).hom) =
                         eqToHom (congrArg (t.app ⟨op S⟩).toFunctor.obj
                           (congrArg (fun h : S ⟶ T => ULift.up (Discrete.mk h)) hg)) ≫
                         eqToHom (congrArg (t.app ⟨op S⟩).toFunctor.obj hobj.symm) ≫
                           p.iso.inv := rfl
                     have hiso : ((E (op S)).obj (ULift.up (Discrete.mk g))).iso.hom =
                         𝟙 _ := rfl
                     rw [key, hiso]
                     show (eqToHom (congrArg (t.app ⟨op S⟩).toFunctor.obj
                          (congrArg (fun h : S ⟶ T => ULift.up (Discrete.mk h)) hg)) ≫
                        eqToHom (congrArg (t.app ⟨op S⟩).toFunctor.obj hobj.symm) ≫
                          p.iso.inv) ≫ p.iso.hom =
                       𝟙 _ ≫ (t.app ⟨op S⟩).toFunctor.map
                         (eqToHom (congrArg (fun h : S ⟶ T => ULift.up (Discrete.mk h)) hg))
                     rw [Category.assoc, Category.assoc, Iso.inv_hom_id,
                       Category.comp_id, Category.id_comp, eqToHom_trans]
                     exact (eqToHom_map _ _).symm)
               exact { faithful := hfaith, full := hfull, essSurj := hess },
             naturality := by
               intro b b' u
               refine NatIso.ofComponents (fun x => ?_) (fun φ => ?_)
               · exact CategoricalPullback.mkIso
                   ((P.prop ⟨b'⟩).isoMk
                     ((eqToIso (congrArg (t.app ⟨b'⟩).toFunctor.obj
                        (congrArg (fun h : b'.unop ⟶ T => ULift.up (Discrete.mk h))
                          (Category.assoc u.unop x.down.as J.subschemeι)))) ≪≫
                       (Cat.Hom.toNatIso (t.naturality u.toLoc)).app
                         (ULift.up (Discrete.mk (x.down.as ≫ J.subschemeι)))))
                   (eqToIso (congrArg (fun h : b'.unop ⟶ T => ULift.up (Discrete.mk h))
                     (Category.assoc u.unop x.down.as J.subschemeι)))
                   (by
                     show (eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
                            (congrArg (fun h : b'.unop ⟶ T => ULift.up (Discrete.mk h))
                              (Category.assoc u.unop x.down.as J.subschemeι))) ≫
                          (t.naturality u.toLoc).hom.toNatTrans.app
                            (ULift.up (Discrete.mk (x.down.as ≫ J.subschemeι)))) ≫
                        (𝟙 _ ≫ (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (𝟙 _) ≫
                          (t.naturality u.toLoc).inv.toNatTrans.app
                            (ULift.up (Discrete.mk (x.down.as ≫ J.subschemeι)))) =
                       𝟙 _ ≫ (t.app ⟨b'⟩).toFunctor.map
                         (eqToHom (congrArg (fun h : b'.unop ⟶ T => ULift.up (Discrete.mk h))
                           (Category.assoc u.unop x.down.as J.subschemeι)))
                     have hnat : (t.naturality u.toLoc).hom.toNatTrans.app
                           (ULift.up (Discrete.mk (x.down.as ≫ J.subschemeι))) ≫
                         (t.naturality u.toLoc).inv.toNatTrans.app
                           (ULift.up (Discrete.mk (x.down.as ≫ J.subschemeι))) = 𝟙 _ :=
                       (Cat.Hom.toNatIso (t.naturality u.toLoc)).hom_inv_id_app _
                     rw [show ((eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
                            (congrArg (fun h : b'.unop ⟶ T => ULift.up (Discrete.mk h))
                              (Category.assoc u.unop x.down.as J.subschemeι))) ≫
                          (t.naturality u.toLoc).hom.toNatTrans.app
                            (ULift.up (Discrete.mk (x.down.as ≫ J.subschemeι)))) ≫
                        (𝟙 _ ≫ ((X.toSchPseudofunctor.map u.toLoc).toFunctor.map (𝟙 _) ≫
                          (t.naturality u.toLoc).inv.toNatTrans.app
                            (ULift.up (Discrete.mk (x.down.as ≫ J.subschemeι)))))) =
                       eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
                            (congrArg (fun h : b'.unop ⟶ T => ULift.up (Discrete.mk h))
                              (Category.assoc u.unop x.down.as J.subschemeι))) ≫
                          ((t.naturality u.toLoc).hom.toNatTrans.app
                              (ULift.up (Discrete.mk (x.down.as ≫ J.subschemeι))) ≫
                            (𝟙 _ ≫ ((X.toSchPseudofunctor.map u.toLoc).toFunctor.map (𝟙 _) ≫
                              (t.naturality u.toLoc).inv.toNatTrans.app
                                (ULift.up (Discrete.mk (x.down.as ≫ J.subschemeι))))))
                         from Category.assoc _ _ _]
                     have hnat' : (t.naturality u.toLoc).hom.toNatTrans.app
                           (ULift.up (Discrete.mk (x.down.as ≫ J.subschemeι))) ≫
                         (𝟙 _ ≫ ((X.toSchPseudofunctor.map u.toLoc).toFunctor.map (𝟙 _) ≫
                           (t.naturality u.toLoc).inv.toNatTrans.app
                             (ULift.up (Discrete.mk (x.down.as ≫ J.subschemeι))))) = 𝟙 _ := by
                       simp only [CategoryTheory.Functor.map_id]
                       exact ((congrArg _ (Category.id_comp _)).trans
                         (congrArg _ (Category.id_comp _))).trans hnat
                     refine (congrArg _ hnat').trans ?_
                     exact (Category.comp_id _).trans
                       ((eqToHom_map _ _).symm.trans (Category.id_comp _).symm))
               · have hxy := (Pseudofunctor.ofPresheaf.objEquiv b).injective
                   (Pseudofunctor.ofPresheaf.eq_of_hom φ)
                 subst hxy
                 rw [show φ = 𝟙 _ from Discrete.hom_eq,
                   CategoryTheory.Functor.map_id]
                 exact ((Category.id_comp _).trans (Category.comp_id _).symm).trans
                   (congrArg _ (CategoryTheory.Functor.map_id _ _)).symm }, by
               show MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion
                 (yoneda.map J.subschemeι)
               exact MorphismProperty.relative_map (f := J.subschemeι) inferInstance⟩

end HodgeAtoms.Stack
