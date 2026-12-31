module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.dual

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- An isomorphism of the modules under two finite locally free pullbacks, read as an isomorphism
of finite locally free sheaves and back, is the isomorphism itself. -/
theorem flfIso_underlying {X X' : Scheme.{u}} {a q : X' ⟶ X} (C : FiniteLocallyFreeSheaf X)
    (e : (Scheme.Modules.pullback a).obj C.obj ≅ (Scheme.Modules.pullback q).obj C.obj) :
    ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a C)).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree X').ι.mapIso
        (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a C) ≪≫
          e ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q C).symm)) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q C)) = e := by
  apply Iso.ext
  have h1 : ∀ {P Q R : X'.Modules} (p : P = Q) (f : Q ⟶ R), eqToHom p.symm ≫ eqToHom p ≫ f = f := by
    intro P Q R p f
    subst p
    simp
  have h2 : ∀ {P Q : X'.Modules} (p : P = Q), eqToHom p ≫ eqToHom p.symm = 𝟙 P := by
    intro P Q p
    subst p
    simp
  change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a C).symm ≫
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a C) ≫ e.hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj q C).symm) ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj q C) = e.hom
  rw [Category.assoc, h1, Category.assoc]
  exact (congrArg (e.hom ≫ ·) (h2 (FiniteLocallyFreeSheaf.pullback_obj_obj q C).symm)).trans
    (Category.comp_id _)

/-- If an isomorphism of two pullbacks of a finite locally free sheaf satisfies the unit law, so does
the induced isomorphism of the pullbacks of the dual. -/
theorem dual_module_unit {X X' : Scheme.{u}} (C : FiniteLocallyFreeSheaf X)
    {a q : X' ⟶ X} {u : X ⟶ X'} (hua : u ≫ a = 𝟙 X) (huq : u ≫ q = 𝟙 X)
    (e : (Scheme.Modules.pullback a).obj C.obj ≅ (Scheme.Modules.pullback q).obj C.obj)
    (he : (Scheme.Modules.pullbackId X).inv.app C.obj ≫
      (Scheme.Modules.pullbackCongr hua.symm).hom.app C.obj ≫
      (Scheme.Modules.pullbackComp u a).inv.app C.obj ≫
      (Scheme.Modules.pullback u).map e.hom ≫
      (Scheme.Modules.pullbackComp u q).hom.app C.obj ≫
      (Scheme.Modules.pullbackCongr huq).hom.app C.obj ≫
      (Scheme.Modules.pullbackId X).hom.app C.obj = 𝟙 C.obj)
    (ψ : (FiniteLocallyFreeSheaf.pullback a).obj (FiniteLocallyFreeSheaf.dual C) ≅
      (FiniteLocallyFreeSheaf.pullback q).obj (FiniteLocallyFreeSheaf.dual C))
    (hψ : ψ = (FiniteLocallyFreeSheaf.pullbackDualIso a C ≪≫
      FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a C) ≪≫
          e ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q C).symm)).symm.op ≪≫
      (FiniteLocallyFreeSheaf.pullbackDualIso q C).symm))
    (Ψ : (Scheme.Modules.pullback a).obj (FiniteLocallyFreeSheaf.dual C).obj ≅
      (Scheme.Modules.pullback q).obj (FiniteLocallyFreeSheaf.dual C).obj)
    (hΨ : Ψ = ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a (FiniteLocallyFreeSheaf.dual C))).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree X').ι.mapIso ψ ≪≫
          eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q (FiniteLocallyFreeSheaf.dual C)))) :
    (Scheme.Modules.pullbackId X).inv.app (FiniteLocallyFreeSheaf.dual C).obj ≫
      (Scheme.Modules.pullbackCongr hua.symm).hom.app (FiniteLocallyFreeSheaf.dual C).obj ≫
      (Scheme.Modules.pullbackComp u a).inv.app (FiniteLocallyFreeSheaf.dual C).obj ≫
      (Scheme.Modules.pullback u).map Ψ.hom ≫
      (Scheme.Modules.pullbackComp u q).hom.app (FiniteLocallyFreeSheaf.dual C).obj ≫
      (Scheme.Modules.pullbackCongr huq).hom.app (FiniteLocallyFreeSheaf.dual C).obj ≫
      (Scheme.Modules.pullbackId X).hom.app (FiniteLocallyFreeSheaf.dual C).obj = 𝟙 (FiniteLocallyFreeSheaf.dual C).obj := by
  subst hΨ
  subst hψ
  refine (flf_unit_iff_module_unit (FiniteLocallyFreeSheaf.dual C) hua huq _).mp
    (dual_flf_unit C hua huq _ ?_)
  refine (flf_unit_iff_module_unit C hua huq _).mpr ?_
  rw [flfIso_underlying C e]
  exact he

/-- If an isomorphism of two pullbacks of a finite locally free sheaf satisfies the cocycle law, so
does the induced isomorphism of the pullbacks of the dual. -/
theorem dual_module_cocycle {X X' X'' : Scheme.{u}} (C : FiniteLocallyFreeSheaf X)
    {a q : X' ⟶ X} {m b r : X'' ⟶ X'} (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a)
    (hmq : m ≫ q = r ≫ q)
    (e : (Scheme.Modules.pullback a).obj C.obj ≅ (Scheme.Modules.pullback q).obj C.obj)
    (he : (Scheme.Modules.pullbackComp m a).inv.app C.obj ≫
      (Scheme.Modules.pullback m).map e.hom ≫
      (Scheme.Modules.pullbackComp m q).hom.app C.obj ≫
      (Scheme.Modules.pullbackCongr hmq).hom.app C.obj =
    (Scheme.Modules.pullbackCongr hma).hom.app C.obj ≫
      (Scheme.Modules.pullbackComp b a).inv.app C.obj ≫
      (Scheme.Modules.pullback b).map e.hom ≫
      (Scheme.Modules.pullbackComp b q).hom.app C.obj ≫
      (Scheme.Modules.pullbackCongr hbq).hom.app C.obj ≫
      (Scheme.Modules.pullbackComp r a).inv.app C.obj ≫
      (Scheme.Modules.pullback r).map e.hom ≫
      (Scheme.Modules.pullbackComp r q).hom.app C.obj)
    (ψ : (FiniteLocallyFreeSheaf.pullback a).obj (FiniteLocallyFreeSheaf.dual C) ≅
      (FiniteLocallyFreeSheaf.pullback q).obj (FiniteLocallyFreeSheaf.dual C))
    (hψ : ψ = (FiniteLocallyFreeSheaf.pullbackDualIso a C ≪≫
      FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a C) ≪≫
          e ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q C).symm)).symm.op ≪≫
      (FiniteLocallyFreeSheaf.pullbackDualIso q C).symm))
    (Ψ : (Scheme.Modules.pullback a).obj (FiniteLocallyFreeSheaf.dual C).obj ≅
      (Scheme.Modules.pullback q).obj (FiniteLocallyFreeSheaf.dual C).obj)
    (hΨ : Ψ = ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a (FiniteLocallyFreeSheaf.dual C))).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree X').ι.mapIso ψ ≪≫
          eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q (FiniteLocallyFreeSheaf.dual C)))) :
    (Scheme.Modules.pullbackComp m a).inv.app (FiniteLocallyFreeSheaf.dual C).obj ≫
      (Scheme.Modules.pullback m).map Ψ.hom ≫
      (Scheme.Modules.pullbackComp m q).hom.app (FiniteLocallyFreeSheaf.dual C).obj ≫
      (Scheme.Modules.pullbackCongr hmq).hom.app (FiniteLocallyFreeSheaf.dual C).obj =
    (Scheme.Modules.pullbackCongr hma).hom.app (FiniteLocallyFreeSheaf.dual C).obj ≫
      (Scheme.Modules.pullbackComp b a).inv.app (FiniteLocallyFreeSheaf.dual C).obj ≫
      (Scheme.Modules.pullback b).map Ψ.hom ≫
      (Scheme.Modules.pullbackComp b q).hom.app (FiniteLocallyFreeSheaf.dual C).obj ≫
      (Scheme.Modules.pullbackCongr hbq).hom.app (FiniteLocallyFreeSheaf.dual C).obj ≫
      (Scheme.Modules.pullbackComp r a).inv.app (FiniteLocallyFreeSheaf.dual C).obj ≫
      (Scheme.Modules.pullback r).map Ψ.hom ≫
      (Scheme.Modules.pullbackComp r q).hom.app (FiniteLocallyFreeSheaf.dual C).obj := by
  subst hΨ
  subst hψ
  refine (flf_cocycle_iff_module_cocycle (FiniteLocallyFreeSheaf.dual C) hma hbq hmq _).mp
    (dual_flf_cocycle C hma hbq hmq _ ?_)
  refine (flf_cocycle_iff_module_cocycle C hma hbq hmq _).mpr ?_
  rw [flfIso_underlying C e]
  exact he

/-- `dual_module_cocycle` for a module known to be finite locally free. -/
theorem dual_module_cocycle_of_isFiniteLocallyFree {X X' X'' : Scheme.{u}} (M : X.Modules)
    (hM : Scheme.Modules.isFiniteLocallyFree X M)
    {a q : X' ⟶ X} {m b r : X'' ⟶ X'} (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a)
    (hmq : m ≫ q = r ≫ q)
    (e : (Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback q).obj M)
    (he : (Scheme.Modules.pullbackComp m a).inv.app M ≫
      (Scheme.Modules.pullback m).map e.hom ≫
      (Scheme.Modules.pullbackComp m q).hom.app M ≫
      (Scheme.Modules.pullbackCongr hmq).hom.app M =
    (Scheme.Modules.pullbackCongr hma).hom.app M ≫
      (Scheme.Modules.pullbackComp b a).inv.app M ≫
      (Scheme.Modules.pullback b).map e.hom ≫
      (Scheme.Modules.pullbackComp b q).hom.app M ≫
      (Scheme.Modules.pullbackCongr hbq).hom.app M ≫
      (Scheme.Modules.pullbackComp r a).inv.app M ≫
      (Scheme.Modules.pullback r).map e.hom ≫
      (Scheme.Modules.pullbackComp r q).hom.app M)
    (ψ : (FiniteLocallyFreeSheaf.pullback a).obj (FiniteLocallyFreeSheaf.dual ⟨M, hM⟩) ≅
      (FiniteLocallyFreeSheaf.pullback q).obj (FiniteLocallyFreeSheaf.dual ⟨M, hM⟩))
    (hψ : ψ = (FiniteLocallyFreeSheaf.pullbackDualIso a ⟨M, hM⟩ ≪≫
      FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a ⟨M, hM⟩) ≪≫
          e ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q ⟨M, hM⟩).symm)).symm.op ≪≫
      (FiniteLocallyFreeSheaf.pullbackDualIso q ⟨M, hM⟩).symm))
    (Ψ : (Scheme.Modules.pullback a).obj (FiniteLocallyFreeSheaf.dual ⟨M, hM⟩).obj ≅
      (Scheme.Modules.pullback q).obj (FiniteLocallyFreeSheaf.dual ⟨M, hM⟩).obj)
    (hΨ : Ψ = ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a (FiniteLocallyFreeSheaf.dual ⟨M, hM⟩))).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree X').ι.mapIso ψ ≪≫
          eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q (FiniteLocallyFreeSheaf.dual ⟨M, hM⟩)))) :
    (Scheme.Modules.pullbackComp m a).inv.app (FiniteLocallyFreeSheaf.dual ⟨M, hM⟩).obj ≫
      (Scheme.Modules.pullback m).map Ψ.hom ≫
      (Scheme.Modules.pullbackComp m q).hom.app (FiniteLocallyFreeSheaf.dual ⟨M, hM⟩).obj ≫
      (Scheme.Modules.pullbackCongr hmq).hom.app (FiniteLocallyFreeSheaf.dual ⟨M, hM⟩).obj =
    (Scheme.Modules.pullbackCongr hma).hom.app (FiniteLocallyFreeSheaf.dual ⟨M, hM⟩).obj ≫
      (Scheme.Modules.pullbackComp b a).inv.app (FiniteLocallyFreeSheaf.dual ⟨M, hM⟩).obj ≫
      (Scheme.Modules.pullback b).map Ψ.hom ≫
      (Scheme.Modules.pullbackComp b q).hom.app (FiniteLocallyFreeSheaf.dual ⟨M, hM⟩).obj ≫
      (Scheme.Modules.pullbackCongr hbq).hom.app (FiniteLocallyFreeSheaf.dual ⟨M, hM⟩).obj ≫
      (Scheme.Modules.pullbackComp r a).inv.app (FiniteLocallyFreeSheaf.dual ⟨M, hM⟩).obj ≫
      (Scheme.Modules.pullback r).map Ψ.hom ≫
      (Scheme.Modules.pullbackComp r q).hom.app (FiniteLocallyFreeSheaf.dual ⟨M, hM⟩).obj :=
  dual_module_cocycle ⟨M, hM⟩ hma hbq hmq e he ψ hψ Ψ hΨ

end HodgeAtoms
