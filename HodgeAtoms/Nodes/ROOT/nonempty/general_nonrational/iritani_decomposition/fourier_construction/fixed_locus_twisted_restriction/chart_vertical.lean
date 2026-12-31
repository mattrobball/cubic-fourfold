module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fibre_arrows

public section
open CategoryTheory Limits
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
/-- A unique lift of the comparison gives a unique arrow on the chart. -/
theorem bigJFixed_chart_vertical {B Z D M T : Type*}
    [Category* B] [Category* Z] [Category* D] [Category* M]
    [Category* T] [Quiver.IsThin T]
    (q : B ⥤ Z) (p : T ⥤ Z) (j : B ⥤ D) [j.Full] [j.Faithful]
    (i : Z ⥤ M) [i.Faithful] (g : D ⥤ M) (e : j ⋙ g ≅ q ⋙ i)
    (x y : CategoricalPullback q p) (r : x.snd ⟶ y.snd) :
    ∃ l : g.obj (j.obj x.fst) ⟶ g.obj (j.obj y.fst),
      l ≫ e.hom.app y.fst ≫ i.map y.iso.hom =
        e.hom.app x.fst ≫ i.map x.iso.hom ≫ i.map (p.map r) ∧
      ((∃! h : j.obj x.fst ⟶ j.obj y.fst, g.map h = l) →
        Nonempty (x ⟶ y) ∧ Subsingleton (x ⟶ y)) := by
  let a := e.app x.fst ≪≫ i.mapIso x.iso
  let b := e.app y.fst ≪≫ i.mapIso y.iso
  let l := a.hom ≫ i.map (p.map r) ≫ b.inv
  have eq : l ≫ b.hom = a.hom ≫ i.map (p.map r) := by
    simp [l]
  have hl : l ≫ e.hom.app y.fst ≫ i.map y.iso.hom =
      e.hom.app x.fst ≫ i.map x.iso.hom ≫ i.map (p.map r) := by
    simpa only [a,b,Iso.trans_hom,Functor.mapIso_hom,Iso.app_hom,Category.assoc] using eq
  refine ⟨l,hl,?_⟩
  rintro ⟨h,hh,hu⟩
  obtain ⟨E⟩ := bigJFixed_fibre_arrows q p j i g e (𝟭 D) (𝟭 M) g
    (Iso.refl g) x y r _ _ (Iso.refl _) (Iso.refl _) l (by simpa using hl)
  refine ⟨⟨E.symm ⟨h,hh⟩⟩,⟨fun u v => E.injective (Subtype.ext ?_)⟩⟩
  exact (hu _ (E u).2).trans (hu _ (E v).2).symm
end HodgeAtoms
