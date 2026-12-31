module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.twist_relation

public noncomputable section
open AlgebraicGeometry CategoryTheory Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open Pseudofunctor.LocallyDiscreteOpToCat
namespace HodgeAtoms

/- Invertible sheaf descent using an explicit presentation of the double and triple
fibre products, with the laws written using module pullback comparisons. -/
set_option maxRecDepth 4096 in
theorem descend_invertible_of_relation {X R P V : Scheme}
    (f : X ⟶ V) (hf : Sieve.ofArrows (fun _ : Unit => X) (fun _ => f) ∈ Scheme.fpqcTopology V)
    (a q : R ⟶ X) (m b r : P ⟶ R)
    (h : IsPullback a q f f) (h' : IsPullback b r q a)
    (hma : m ≫ a = b ≫ a) (hmq : m ≫ q = r ≫ q) (hbq : b ≫ q = r ≫ a)
    (L : InvertibleSheaf X)
    (i : (pullback a).obj L.obj ≅ (pullback q).obj L.obj)
    (hc : (pullbackComp m a).inv.app L.obj ≫ (pullback m).map i.hom ≫
      (pullbackComp m q).hom.app L.obj ≫ (pullbackCongr hmq).hom.app L.obj =
      (pullbackCongr hma).hom.app L.obj ≫
      (pullbackComp b a).inv.app L.obj ≫ (pullback b).map i.hom ≫
      (pullbackComp b q).hom.app L.obj ≫ (pullbackCongr hbq).hom.app L.obj ≫
      (pullbackComp r a).inv.app L.obj ≫ (pullback r).map i.hom ≫
      (pullbackComp r q).hom.app L.obj) :
    ∃ M : InvertibleSheaf V, Nonempty ((pullback f).obj M.obj ≅ L.obj) := by
  let E := (InvertibleSheaf.toQuasicoherent X).obj L
  let e : (qcohPseudofunctor.map a.op.toLoc).toFunctor.obj E ≅
      (qcohPseudofunctor.map q.op.toLoc).toFunctor.obj E :=
    (SheafOfModules.isQuasicoherent R.ringCatSheaf).isoMk i
  have he {Z : Scheme} (t : Z ⟶ R) (x y : Z ⟶ X) (hx : t ≫ a = x) (hy : t ≫ q = y) :
      (pullHom (F := qcohPseudofunctor) (M₁ := E) (M₂ := E) (f₁ := a) (f₂ := q)
        e.hom t x y hx hy).hom =
      (pullbackCongr hx.symm).hom.app L.obj ≫
        (pullbackComp t a).inv.app L.obj ≫ (pullback t).map i.hom ≫
        (pullbackComp t q).hom.app L.obj ≫ (pullbackCongr hy).hom.app L.obj := by
    subst x y
    simp only [pullHom, op_comp, Quiver.Hom.comp_toLoc,
      Pseudofunctor.mapComp'_eq_mapComp,
      pullbackCongr, eqToIso_refl,
      Iso.refl_hom, NatTrans.id_app, Category.id_comp, Category.comp_id]
    rfl
  have hD : ∃ D : qcohPseudofunctor.DescentData (fun _ : Unit => f), D.obj () = E := by
    refine exists_descentData_of_relation qcohPseudofunctor f a q m b r h h'
      hma hmq E e.hom ?_
    · apply ObjectProperty.hom_ext
      have H := congrArg₂ (fun x y => x ≫ y)
        (he b (m ≫ a) (r ≫ a) hma.symm h'.w) (he r (r ≫ a) (r ≫ q) rfl rfl)
      refine H.trans (Eq.trans ?_ (he m (m ≫ a) (r ≫ q) rfl hmq).symm)
      have eid (z : P ⟶ X) :
          (pullbackCongr (show z = z from rfl)).hom.app L.obj = 𝟙 _ := rfl
      simp only [eid, Category.id_comp, Category.comp_id]
      exact hc.symm
  obtain ⟨D, hE⟩ := hD
  obtain ⟨M, ⟨e⟩⟩ := exists_invertibleSheaf_nonempty_iso_of_mem_fpqcTopology
    (fun _ : Unit => f) hf D (by rintro ⟨⟩; rw [hE]; exact L.property)
  let i := Pseudofunctor.DescentData.isoApp e ()
  exact ⟨M, ⟨(SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapIso (i ≪≫ eqToIso hE)⟩⟩

end HodgeAtoms
