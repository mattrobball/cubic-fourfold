module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.ContactPairLaw
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_jet_commutes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_power_frame_of_cartier.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_power_frame_of_cartier

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalCategory

namespace HodgeAtoms

universe u v u' v' u'' v''
section
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {E : Type u''} [Category.{v''} E] [MonoidalCategory E]
  {A B : C}

theorem contactPairLaw_conjugate {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
    {P Q : C ⥤ E} [P.Monoidal] [Q.Monoidal]
    (K : D ⥤ E) [K.Monoidal] (c : P ≅ F ⋙ K) (d : Q ≅ G ⋙ K)
    [c.hom.IsMonoidal] [d.hom.IsMonoidal]
    (e : 𝟙_ C ≅ A ⊗ B) (m : B ⟶ 𝟙_ C)
    {j : F.obj A ≅ G.obj A} {i : F.obj B ≅ G.obj B}
    (h : ContactPairLaw (contactPairPull F e) (F.map m ≫ η F)
      (contactPairPull G e) (G.map m ≫ η G) j i) :
    ContactPairLaw (contactPairPull P e) (P.map m ≫ η P)
      (contactPairPull Q e) (Q.map m ≫ η Q)
      (c.app A ≪≫ K.mapIso j ≪≫ d.symm.app A)
      (c.app B ≪≫ K.mapIso i ≪≫ d.symm.app B) := by
  have h₁ := contactPairLaw_change c e m
  have : NatTrans.IsMonoidal d.symm.hom := by
    change NatTrans.IsMonoidal d.inv
    infer_instance
  have h₂ := contactPairLaw_change d.symm e m
  have h₃ := contactPairLaw_pull K h
  simp only [contactPairPull_comp, Functor.comp_map, comp_η] at h₁ h₂
  simp only [Functor.map_comp, Category.assoc] at h₃
  exact contactPairLaw_comp h₁ (contactPairLaw_comp h₃ h₂)

end
variable {X Y V W Z : Scheme.{u}} {A B : X.Modules}

theorem contactPairLaw_onScheme (s : Y ⟶ X) (t : W ⟶ V) {a b : W ⟶ Y} {p q : V ⟶ X}
    (ha : t ≫ p = a ≫ s) (hb : t ≫ q = b ≫ s) (e : 𝟙_ X.Modules ≅ A ⊗ B) (m : B ⟶ 𝟙_ X.Modules)
    {j : (pullback p).obj A ≅ (pullback q).obj A} {i : (pullback p).obj B ≅ (pullback q).obj B}
    (h : ContactPairLaw (contactPairPull (pullback p) e) ((pullback p).map m ≫ (pullbackObjUnitIso p).hom)
      (contactPairPull (pullback q) e) ((pullback q).map m ≫ (pullbackObjUnitIso q).hom) j i) :
    ContactPairLaw (contactPairPull (pullback a) (contactPairPull (pullback s) e))
      ((pullback a).map ((pullback s).map m ≫ (pullbackObjUnitIso s).hom) ≫ (pullbackObjUnitIso a).hom)
      (contactPairPull (pullback b) (contactPairPull (pullback s) e))
      ((pullback b).map ((pullback s).map m ≫ (pullbackObjUnitIso s).hom) ≫ (pullbackObjUnitIso b).hom)
      (contactAlongMark s t ha hb j) (contactAlongMark s t ha hb i) := by
  let c := pullbackComp a s ≪≫ pullbackCongr ha.symm ≪≫ (pullbackComp t p).symm
  let d := pullbackComp b s ≪≫ pullbackCongr hb.symm ≪≫ (pullbackComp t q).symm
  have := contactPowerCongr ha.symm
  have := contactPowerCongr hb.symm
  have : NatTrans.IsMonoidal c.hom := by
    dsimp only [c, Iso.trans_hom, Iso.symm_hom]
    infer_instance
  have : NatTrans.IsMonoidal d.hom := by
    dsimp only [d, Iso.trans_hom, Iso.symm_hom]
    infer_instance
  rw [← pullback_η, ← pullback_η] at h
  have h' := contactPairLaw_conjugate (pullback t) c d e m h
  simp only [contactPairPull_comp, Functor.comp_map, comp_η, pullback_η] at h'
  have eq {M : X.Modules} (l : (pullback p).obj M ≅ (pullback q).obj M) :
      contactAlongMark s t ha hb l = c.app M ≪≫ (pullback t).mapIso l ≪≫ d.symm.app M := by
    ext1
    rw [contactPowerMark_eq]
    rfl
  rw [eq, eq]
  simpa only [Functor.map_comp, Category.assoc] using h'


theorem contactPairLaw_frame {A₀ B₀ : Y.Modules} {N : Y.Modules} {M : W.Modules}
    (a b : W ⟶ Y) (e : 𝟙_ Y.Modules ≅ A₀ ⊗ B₀) (n : A₀ ≅ N)
    (ta : (pullback a).obj N ≅ M) (tb : (pullback b).obj N ≅ M)
    (j : (pullback a).obj A₀ ≅ (pullback b).obj A₀)
    (i : (pullback a).obj B₀ ≅ (pullback b).obj B₀)
    (he : (contactPairPull (pullback a) e).hom ≫ (j.hom ⊗ₘ i.hom) =
      (contactPairPull (pullback b) e).hom)
    (hn : (pullback a).map n.hom ≫ ta.hom = j.hom ≫ (pullback b).map n.hom ≫ tb.hom) :
    let E := e ≪≫ (n ⊗ᵢ Iso.refl B₀)
    (pullbackObjUnitIso a).inv ≫ (pullback a).map E.hom ≫ δ (pullback a) N B₀ ≫
        (ta.hom ⊗ₘ i.hom) =
      (pullbackObjUnitIso b).inv ≫ (pullback b).map E.hom ≫ δ (pullback b) N B₀ ≫
        (tb.hom ⊗ₘ 𝟙 _) := by
  intro E
  have hh := congrArg (fun z => z ≫ (((pullback b).map n.hom ≫ tb.hom) ⊗ₘ 𝟙 ((pullback b).obj B₀))) he
  simp only [E, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Functor.map_comp, Category.assoc,
    ← δ_natural_assoc, tensorHom_comp_tensorHom, CategoryTheory.Functor.map_id, Category.id_comp, hn]
  simp only [← pullback_ε]
  have hu (f : W ⟶ Y) : (contactPairPull (pullback f) e).hom =
      ε (pullback f) ≫ (pullback f).map e.hom ≫ δ (pullback f) A₀ B₀ := by
    simpa only [CategoryTheory.Functor.map_id, tensorHom_id, id_whiskerRight, Category.comp_id]
      using contactPairPull_map (pullback f) e (𝟙 A₀) (𝟙 B₀)
  simpa only [hu, Category.assoc, tensorHom_comp_tensorHom, Category.comp_id] using hh

end HodgeAtoms
