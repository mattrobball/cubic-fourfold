module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactPairLaw_alongMark
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactPairEval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_power_frame_of_cartier

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalCategory

namespace HodgeAtoms

universe u
variable {X Y Z R V W U : Scheme.{u}} {A B : X.Modules}

theorem contactPairLaw_restrict (a b : Y ⟶ X) (k : Z ⟶ Y) (a' b' : Z ⟶ X)
    (ha : a' = k ≫ a) (hb : b' = k ≫ b)
    (e : 𝟙_ X.Modules ≅ A ⊗ B) (m : B ⟶ 𝟙_ X.Modules)
    {j : (pullback a).obj A ≅ (pullback b).obj A}
    {i : (pullback a).obj B ≅ (pullback b).obj B}
    (h : ContactPairLaw (contactPairPull (pullback a) e) ((pullback a).map m ≫ (pullbackObjUnitIso a).hom)
      (contactPairPull (pullback b) e) ((pullback b).map m ≫ (pullbackObjUnitIso b).hom) j i) :
    let j' := (pullbackCongr ha).app A ≪≫ (pullbackComp k a).symm.app A ≪≫
      (pullback k).mapIso j ≪≫ (pullbackComp k b).app A ≪≫ (pullbackCongr hb).symm.app A
    ∃ i', ContactPairLaw (contactPairPull (pullback a') e) ((pullback a').map m ≫ (pullbackObjUnitIso a').hom)
      (contactPairPull (pullback b') e) ((pullback b').map m ≫ (pullbackObjUnitIso b').hom) j' i' := by
  intro j'
  let c := pullbackCongr ha ≪≫ (pullbackComp k a).symm
  let d := pullbackCongr hb ≪≫ (pullbackComp k b).symm
  have := contactPowerCongr ha
  have := contactPowerCongr hb
  have : NatTrans.IsMonoidal c.hom := by
    dsimp only [c, Iso.trans_hom, Iso.symm_hom]
    infer_instance
  have : NatTrans.IsMonoidal d.hom := by
    dsimp only [d, Iso.trans_hom, Iso.symm_hom]
    infer_instance
  rw [← pullback_η, ← pullback_η] at h
  have hh := contactPairLaw_conjugate (pullback k) c d e m h
  have hj : j' = c.app A ≪≫ (pullback k).mapIso j ≪≫ d.symm.app A := by
    ext1
    simp only [j', c, d, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.trans_inv,
      Iso.symm_inv, NatTrans.comp_app, Category.assoc]
  rw [hj, ← pullback_η, ← pullback_η]
  exact ⟨_, hh⟩

theorem contactPairLaw_ideal (a b : Y ⟶ X) (L : InvertibleSheaf X)
    (hB : L.obj = B) (m : B ⟶ 𝟙_ X.Modules)
    (j : (pullback a).obj L.dual.obj ≅ (pullback b).obj L.dual.obj)
    (i : (pullback a).obj L.obj ≅ (pullback b).obj L.obj)
    (hi : i.hom ≫ (pullback b).map (eqToHom hB ≫ m) ≫ (pullbackObjUnitIso b).hom =
      (pullback a).map (eqToHom hB ≫ m) ≫ (pullbackObjUnitIso a).hom)
    (hd : (contactPairPull (pullback a) (contactPairEval L)).hom ≫ (j.hom ⊗ₘ i.hom) =
      (contactPairPull (pullback b) (contactPairEval L)).hom) :
    ∃ (e : 𝟙_ X.Modules ≅ L.dual.obj ⊗ B), ∃ i',
      ContactPairLaw (contactPairPull (pullback a) e) ((pullback a).map m ≫ (pullbackObjUnitIso a).hom)
        (contactPairPull (pullback b) e) ((pullback b).map m ≫ (pullbackObjUnitIso b).hom) j i' := by
  subst B
  rw [eqToHom_refl, Category.id_comp] at hi
  exact ⟨contactPairEval L, i, hi, hd⟩

theorem contactPairLaw_alongMark (f : R ⟶ X) (s : U ⟶ R) (t : W ⟶ V) (u : V ⟶ Z)
    {a b : W ⟶ U} {p q : V ⟶ R} {x y : Z ⟶ X}
    (ha : t ≫ p = a ≫ s) (hb : t ≫ q = b ≫ s) (hp : u ≫ x = p ≫ f) (hq : u ≫ y = q ≫ f)
    (e : 𝟙_ X.Modules ≅ A ⊗ B) (m : B ⟶ 𝟙_ X.Modules)
    {j : (pullback x).obj A ≅ (pullback y).obj A}
    {i : (pullback x).obj B ≅ (pullback y).obj B}
    (h : ContactPairLaw (contactPairPull (pullback x) e) ((pullback x).map m ≫ (pullbackObjUnitIso x).hom)
      (contactPairPull (pullback y) e) ((pullback y).map m ≫ (pullbackObjUnitIso y).hom) j i)
    {N : U.Modules} {M : W.Modules}
    (n : (pullback s).obj ((pullback f).obj A) ≅ N)
    (ta : (pullback a).obj N ≅ M) (tb : (pullback b).obj N ≅ M)
    (hn : (pullback a).map n.hom ≫ ta.hom =
      (contactAlongMark s t ha hb (contactAlongMark f u hp hq j)).hom ≫
        (pullback b).map n.hom ≫ tb.hom) :
    let B₀ := (pullback f).obj B
    let m₀ := (pullback f).map m ≫ (pullbackObjUnitIso f).hom
    let E := contactPairPull (pullback s) (contactPairPull (pullback f) e) ≪≫
      (n ⊗ᵢ Iso.refl ((pullback s).obj B₀))
    ∃ l : (pullback p).obj B₀ ≅ (pullback q).obj B₀,
      l.hom ≫ (pullback q).map m₀ ≫ (pullbackObjUnitIso q).hom =
        (pullback p).map m₀ ≫ (pullbackObjUnitIso p).hom ∧
      (pullbackObjUnitIso a).inv ≫ (pullback a).map E.hom ≫ δ (pullback a) N ((pullback s).obj B₀) ≫
        (ta.hom ⊗ₘ (contactAlongMark s t ha hb l).hom) =
      (pullbackObjUnitIso b).inv ≫ (pullback b).map E.hom ≫ δ (pullback b) N ((pullback s).obj B₀) ≫
        (tb.hom ⊗ₘ 𝟙 _) := by
  intro B₀ m₀ E
  have h₁ := contactPairLaw_onScheme f u hp hq e m h
  have h₂ := contactPairLaw_onScheme s t ha hb _ m₀ h₁
  exact ⟨_, h₁.1, contactPairLaw_frame a b _ n ta tb _ _ h₂.2 hn⟩

end HodgeAtoms
