module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_jet_commutes
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import HodgeAtoms.Nodes.Concepts.scheme_section_cotangent_pullback

public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.NaiveCotangentBaseChangeConormalCompatibility
public import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VirtualNormalBundleImmersionCounterparts
public import StacksFrontier.AlgebraicGeometry.ClosedImmersion.IdealSheafSpelling
public import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.Glue.PushForward
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
public import StacksFrontier.AlgebraicGeometry.ConormalSequenceSplit.ShortExact

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_jet_commutes
import all TauCeti.AlgebraicGeometry.IdealSheaf.Module
import all HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
import all TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open Scheme.Modules HodgeAtoms.Nodes.Concepts

namespace HodgeAtoms

universe u

open Stacks.Immersion Stacks.ClosedImmersion Stacks.ConormalSequenceRight
open HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem contact_ideal_bridge {E C : Scheme.{u}} (s : E ⟶ C)
    [IsClosedImmersion s] :
    ∃ e : s.ker.sheaf ≅ idealSheaf s.toLRSHom.toShHom,
      e.hom ≫ idealSheafι s.toLRSHom.toShHom = s.ker.sheafι := by
  let K := Stacks.Root.SheafOfModules.kerSubmodule (Stacks.Divisors.structureModuleHom s)
  have h : s.ker.submodule = K := by
    ext U x
    rw [Scheme.IdealSheafData.submodule_obj]
    rw [Scheme.IdealSheafData.mem_sections_iff]
    change (s.imageι.app U.unop).hom x = 0 ↔ (s.app U.unop).hom x = 0
    have hzero : (s.app U.unop).hom x = 0 ↔
        ((s.toImage ≫ s.imageι).app U.unop).hom x = 0 := by rw [s.toImage_imageι]
    rw [hzero, Scheme.Hom.comp_app]
    have hinj := (ConcreteCategory.bijective_of_isIso
      (s.toImage.app (s.imageι ⁻¹ᵁ U.unop))).injective
    exact ⟨fun h => by simp [h], fun h => hinj (h.trans (map_zero _).symm)⟩
  have aux : ∀ A : (SheafOfModules.unit C.ringCatSheaf).Submodule, A = K →
      ∃ e : A.toSheafOfModules ≅ idealSheaf s.toLRSHom.toShHom,
        e.hom ≫ idealSheafι s.toLRSHom.toShHom = A.ι := by
    rintro _ rfl
    refine ⟨(Stacks.Divisors.idealSheafIsoKerSubmodule s).symm, ?_⟩
    exact (Iso.inv_comp_eq _).mpr
      (Stacks.Divisors.idealSheafIsoKerSubmodule_hom_comp_ι s).symm
  exact aux _ h

theorem contact_square_transport {C V E U : Type*} [Category* C] [Category* V]
    [Category* E] [Category* U] (S : C ⥤ E) (T : V ⥤ U) (P Q : C ⥤ V) (F G : E ⥤ U)
    (A : S ⋙ F ≅ P ⋙ T) (B : S ⋙ G ≅ Q ⋙ T)
    {J I : C} {N : E} {M : V} {D : U} (e : J ≅ I) (x : S.obj I ≅ N)
    (y : T.obj M ≅ D) (l : P.obj J ≅ Q.obj J) (p : P.obj I ⟶ M) (q : Q.obj I ⟶ M)
    (h : l.hom ≫ Q.map e.hom ≫ q = P.map e.hom ≫ p) :
    F.map (S.map e.hom ≫ x.hom) ≫ F.map x.inv ≫ A.hom.app I ≫ T.map p ≫ y.hom =
      ((A.hom.app J ≫ T.map l.hom ≫ B.inv.app J) ≫
        G.map (S.map e.hom ≫ x.hom) ≫ G.map x.inv ≫ B.hom.app I ≫ T.map q ≫ y.hom) := by
  have na := A.hom.naturality_assoc e.hom (Z := D)
  have nb := B.hom.naturality_assoc e.hom (Z := D)
  dsimp only [Functor.comp_map] at na nb
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_map_assoc, na, nb,
    Iso.inv_hom_id_app_assoc]
  simp only [← Functor.map_comp_assoc, h]

set_option backward.isDefEq.respectTransparency false in
theorem contact_ideal_map_eq {E C U V : Scheme.{u}}
    (s : E ⟶ C) (t : U ⟶ V)
    (J : C.IdealSheafData) (e : J.sheaf ≅ idealSheaf s.toLRSHom.toShHom)
    (he : e.hom ≫ idealSheafι s.toLRSHom.toShHom = J.sheafι)
    {a b : U ⟶ E} {p q : V ⟶ C} (ha : t ≫ p = a ≫ s) (hb : t ≫ q = b ≫ s)
    (l : (pullback p).obj J.sheaf ≅ (pullback q).obj J.sheaf)
    (hl : l.hom ≫ (pullback q).map J.sheafι ≫ (pullbackObjUnitIso q).hom =
          (pullback p).map J.sheafι ≫ (pullbackObjUnitIso p).hom) :
    let mp : (pullback p).obj (idealSheaf s.toLRSHom.toShHom) ⟶
        idealSheaf t.toLRSHom.toShHom := idealSheafMap (i := t.toLRSHom.toShHom) (j := s.toLRSHom.toShHom) (k := p.toLRSHom.toShHom) (f := a.toLRSHom.toShHom) (toShHom_square ha)
    let mq : (pullback q).obj (idealSheaf s.toLRSHom.toShHom) ⟶
        idealSheaf t.toLRSHom.toShHom := idealSheafMap (i := t.toLRSHom.toShHom) (j := s.toLRSHom.toShHom) (k := q.toLRSHom.toShHom) (f := b.toLRSHom.toShHom) (toShHom_square hb)
    l.hom ≫ (pullback q).map e.hom ≫ mq = (pullback p).map e.hom ≫ mp := by
  intro mp mq
  have hp : mp ≫ idealSheafι t.toLRSHom.toShHom =
      (pullback p).map (idealSheafι s.toLRSHom.toShHom) ≫ (pullbackObjUnitIso p).hom :=
    idealSheafMap_comp_ι (i := t.toLRSHom.toShHom) (j := s.toLRSHom.toShHom) (k := p.toLRSHom.toShHom) (f := a.toLRSHom.toShHom) (toShHom_square ha)
  have hq : mq ≫ idealSheafι t.toLRSHom.toShHom =
      (pullback q).map (idealSheafι s.toLRSHom.toShHom) ≫ (pullbackObjUnitIso q).hom :=
    idealSheafMap_comp_ι (i := t.toLRSHom.toShHom) (j := s.toLRSHom.toShHom) (k := q.toLRSHom.toShHom) (f := b.toLRSHom.toShHom) (toShHom_square hb)
  apply (cancel_mono (idealSheafι t.toLRSHom.toShHom)).mp
  simp only [Category.assoc, hp, hq, ← Functor.map_comp_assoc, he]
  exact hl

set_option backward.isDefEq.respectTransparency false in
theorem contact_ideal_transition {E C U V : Scheme.{u}}
    (s : E ⟶ C) (t : U ⟶ V) [IsClosedImmersion s] [IsClosedImmersion t]
    (J : C.IdealSheafData) (e : J.sheaf ≅ idealSheaf s.toLRSHom.toShHom)
    (he : e.hom ≫ idealSheafι s.toLRSHom.toShHom = J.sheafι)
    {a b : U ⟶ E} {p q : V ⟶ C} (ha : t ≫ p = a ≫ s) (hb : t ≫ q = b ≫ s)
    (l : (pullback p).obj J.sheaf ≅ (pullback q).obj J.sheaf)
    (hl : l.hom ≫ (pullback q).map J.sheafι ≫ (pullbackObjUnitIso q).hom =
          (pullback p).map J.sheafι ≫ (pullbackObjUnitIso p).hom) :
    let d := (pullback s).mapIso e ≪≫ conormalSheafSelfIso s
    (pullback a).map d.hom ≫ immersionConormalSheafMap t s a p (toShHom_square ha) =
      (contactAlongMark s t ha hb l).hom ≫ (pullback b).map d.hom ≫
        immersionConormalSheafMap t s b q (toShHom_square hb) := by
  let A := (pullbackComp a s ≪≫ pullbackCongr ha.symm ≪≫ (pullbackComp t p).symm)
  let B := (pullbackComp b s ≪≫ pullbackCongr hb.symm ≪≫ (pullbackComp t q).symm)
  intro d
  rw [immersionConormalSheafMap_eq_pullback_idealSheafMap,
      immersionConormalSheafMap_eq_pullback_idealSheafMap]
  exact contact_square_transport (pullback s) (pullback t) (pullback p) (pullback q)
    (pullback a) (pullback b) A B e (conormalSheafSelfIso s) (conormalSheafSelfIso t)
    (M := idealSheaf t.toLRSHom.toShHom) l (idealSheafMap (i := t.toLRSHom.toShHom) (j := s.toLRSHom.toShHom) (k := p.toLRSHom.toShHom) (f := a.toLRSHom.toShHom) (toShHom_square ha)) (idealSheafMap (i := t.toLRSHom.toShHom) (j := s.toLRSHom.toShHom) (k := q.toLRSHom.toShHom) (f := b.toLRSHom.toShHom) (toShHom_square hb))
    (contact_ideal_map_eq s t J e he ha hb l hl)

theorem contact_gw_map {C V E U : Type*} [Category* C] [Category* V]
    [Category* E] [Category* U] (S : C ⥤ E) (T : V ⥤ U) (P : C ⥤ V) (F : E ⥤ U)
    (A : S ⋙ F ≅ P ⋙ T)
    {I J : C} {I' J' : V} {N : E} {M : U} (e : J ≅ I) (e' : J' ≅ I')
    (x : N ≅ S.obj J) (y : M ≅ T.obj J') (r : P.obj I ⟶ I') :
    F.map ((S.mapIso e.symm ≪≫ x.symm).hom) ≫ F.map x.hom ≫
      A.hom.app J ≫ T.map (P.map e.hom ≫ r ≫ e'.inv) ≫ y.inv =
    (A.hom.app I ≫ T.map r) ≫ (T.mapIso e'.symm ≪≫ y.symm).hom := by
  have na := A.hom.naturality_assoc e.inv (Z := M)
  dsimp only [Functor.comp_map] at na
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp,
    Category.assoc, Iso.inv_hom_id_map_assoc, na]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id]
  rw [P.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
theorem contact_conormal_differential {E C U V : Scheme.{u}} (π : C ⟶ E) (s : E ⟶ C)
    (ρ : V ⟶ U) (t : U ⟶ V) [IsImmersion s] [IsImmersion t]
    (a : U ⟶ E) (p : V ⟶ C) (hp : p ≫ π = ρ ≫ a) (ha : t ≫ p = a ≫ s) :
    let e := (pullback s).mapIso (gwCotangentΩIsoRelativeDifferentials π).symm ≪≫
      eqToIso (gwMarkedSectionCotangentLine_eq_pullback π s).symm
    let e' := (pullback t).mapIso (gwCotangentΩIsoRelativeDifferentials ρ).symm ≪≫
      eqToIso (gwMarkedSectionCotangentLine_eq_pullback ρ t).symm
    (pullback a).map e.hom ≫ schemeSectionCotangentPullback π s ρ t a p a hp ha =
      pullbackSquareDifferentialsMap s t a p ha π ρ a hp ≫ e'.hom := by
  intro e e'
  rw [schemeSectionCotangentPullback_eq_relativeDifferentials]
  rw [← Category.assoc ((pullbackCongr ha.symm).hom.app _),
      ← Category.assoc ((pullbackComp a s).hom.app _)]
  exact contact_gw_map (pullback s) (pullback t) (pullback p) (pullback a)
    (pullbackComp a s ≪≫ pullbackCongr ha.symm ≪≫ (pullbackComp t p).symm)
    (gwCotangentΩIsoRelativeDifferentials π) (gwCotangentΩIsoRelativeDifferentials ρ)
    (eqToIso (gwMarkedSectionCotangentLine_eq_pullback π s))
    (eqToIso (gwMarkedSectionCotangentLine_eq_pullback ρ t))
    (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap p π ρ a hp)

theorem contact_conormal_glue {E U : Type*} [Category* E] [Category* U] (F : E ⥤ U)
    {I J K L : E} {I' J' K' L' : U} (x : I ≅ J) (x' : I' ≅ J')
    (d : I ⟶ K) (d' : I' ⟶ K') (e : K ≅ L) (e' : K' ≅ L')
    (f : F.obj I ⟶ I') (g : F.obj J ⟶ J') (r : F.obj K ⟶ K') (w : F.obj L ⟶ L')
    (h : F.map x.hom ≫ g = f ≫ x'.hom) (k : f ≫ d' = F.map d ≫ r)
    (m : F.map e.hom ≫ w = r ≫ e'.hom) :
    F.map (x.inv ≫ d ≫ e.hom) ≫ w = g ≫ x'.inv ≫ d' ≫ e'.hom := by
  apply (cancel_epi (F.map x.hom)).mp
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_map_assoc, m]
  rw [← Category.assoc (F.map x.hom), h, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc f, k, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem contact_conormal_open {E U : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily E n) (R : PointedPrestableFamily U n) (j : Fin n)
    (Ω : P.total.Opens) (s : E ⟶ Ω.toScheme) [IsClosedImmersion s] (hs : s ≫ Ω.ι = P.marking j)
    (W : R.total.Opens) (t : U ⟶ W.toScheme) [IsClosedImmersion t] (ht : t ≫ W.ι = R.marking j)
    (a : U ⟶ E) (φ : R.total ⟶ P.total) (hφ : IsPullback φ R.toBase P.toBase a)
    (eφ : R.marking j ≫ φ = a ≫ P.marking j)
    (p : W.toScheme ⟶ Ω.toScheme) (hp : p ≫ Ω.ι = W.ι ≫ φ) (ha : t ≫ p = a ≫ s) :
    let d := (Stacks.Conormal.DefiningIdealBridge.conormalSheafBridge (P.marking j)).inv ≫
      conormalDifferential (P.marking j) P.toBase
    let d' := (Stacks.Conormal.DefiningIdealBridge.conormalSheafBridge (R.marking j)).inv ≫
      conormalDifferential (R.marking j) R.toBase
    let e := (pullback (P.marking j)).mapIso (gwCotangentΩIsoRelativeDifferentials P.toBase).symm ≪≫
      eqToIso (gwMarkedSectionCotangentLine_eq_pullback P.toBase (P.marking j)).symm
    let e' := (pullback (R.marking j)).mapIso (gwCotangentΩIsoRelativeDifferentials R.toBase).symm ≪≫
      eqToIso (gwMarkedSectionCotangentLine_eq_pullback R.toBase (R.marking j)).symm
    (pullback a).map ((Stacks.Chow.immersionConormalSheafFactorIso Ω s hs).inv ≫ d ≫ e.hom) ≫
        schemeSectionCotangentPullback P.toBase (P.marking j) R.toBase (R.marking j) a φ a hφ.w eφ =
      immersionConormalSheafMap t s a p (toShHom_square ha) ≫
        (Stacks.Chow.immersionConormalSheafFactorIso W t ht).inv ≫ d' ≫ e'.hom := by
  intro d d' e e'
  exact contact_conormal_glue (pullback a)
    (Stacks.Chow.immersionConormalSheafFactorIso Ω s hs)
    (Stacks.Chow.immersionConormalSheafFactorIso W t ht) d d' e e'
    (immersionConormalSheafMap (R.marking j) (P.marking j) a φ (toShHom_square eφ))
    (immersionConormalSheafMap t s a p (toShHom_square ha))
    (pullbackSquareDifferentialsMap (P.marking j) (R.marking j) a φ eφ P.toBase R.toBase a hφ.w)
    (schemeSectionCotangentPullback P.toBase (P.marking j) R.toBase (R.marking j) a φ a hφ.w eφ)
    (Stacks.Chow.immersionConormalSheafMap_openFactor hs ht hp ha eφ)
    (immersionConormalSheafMap_comp_conormalDifferential (P.marking j) (R.marking j)
      a φ eφ P.toBase R.toBase a hφ.w)
    (contact_conormal_differential P.toBase (P.marking j) R.toBase (R.marking j) a φ hφ.w eφ)

theorem contact_two_squares {E U : Type*} [Category* E] [Category* U] (F G : E ⥤ U)
    {I J K : E} {M N : U} (x : I ≅ J) (y : J ≅ K) (u : M ⟶ N)
    (l : F.obj I ≅ G.obj I) (p : F.obj J ⟶ M) (q : G.obj J ⟶ M)
    (r : F.obj K ⟶ N) (s : G.obj K ⟶ N)
    (h : F.map x.hom ≫ p = l.hom ≫ G.map x.hom ≫ q)
    (m : F.map y.hom ≫ r = p ≫ u) (k : G.map y.hom ≫ s = q ≫ u) :
    F.map (x ≪≫ y).hom ≫ r = l.hom ≫ G.map (x ≪≫ y).hom ≫ s := by
  simp only [Iso.trans_hom, Functor.map_comp, Category.assoc, m, k]
  rw [← Category.assoc, h]
  simp only [Category.assoc]

end HodgeAtoms
