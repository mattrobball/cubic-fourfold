module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cell_loop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_smul
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.witness_label

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option cleanup.letToHave false
/-- Scalar action also passes forward along an intertwining isomorphism
when the functions on the two bases agree by pullback. -/
theorem bigJFixed_square_smul {A : StackInGroupoids.{0}} (L : StackFiniteLocallyFreeModule A)
    {x y : A.toSchPseudofunctor.CoGrothendieck} (e : x ≅ y)
    (a : x ⟶ x) (b : y ⟶ y) (h : a ≫ e.hom = e.hom ≫ b)
    (r : Γ(y.base, ⊤)) (s : Γ(x.base, ⊤)) (hr : e.hom.base.appTop.hom r = s)
    (ha : ∀ v, L.carrier.val.map a.op v = gammaSmul' L s v) :
    ∀ v, L.carrier.val.map b.op v = gammaSmul' L r v := by
  intro v
  have k : L.carrier.val.map e.hom.op (L.carrier.val.map b.op v) =
      L.carrier.val.map e.hom.op (gammaSmul' L r v) := by
    refine (L.carrier.val.map_comp_apply b.op e.hom.op v).symm.trans ?_
    rw [← op_comp,← h,op_comp]
    exact (L.carrier.val.map_comp_apply e.hom.op a.op v).trans
      ((ha _).trans (carrier_map_gammaSmul_id L e.hom r s hr v).symm)
  have left (v : L.carrier.val.obj (op y)) :
      L.carrier.val.map e.inv.op (L.carrier.val.map e.hom.op v) = v := by
    rw [← L.carrier.val.map_comp_apply,← op_comp,e.inv_hom_id,op_id,L.carrier.val.map_id]
    rfl
  exact (left _).symm.trans ((congrArg (fun z => L.carrier.val.map e.inv.op z) k).trans (left _))

/-- Two successive vertical comparisons preserve the given function on the test scheme. -/
theorem bigJFixed_fibre_smul {Y : SchPseudofunctor.{0}}
    {hG : IsGroupoidValued Y} {hS : Y.IsStack Scheme.fppfTopology}
    (L : StackFiniteLocallyFreeModule (⟨Y,hG,hS⟩ : StackInGroupoids))
    {V : Scheme.{0}} {r s z : Y.obj ⟨op V⟩} (f : r ⟶ r) (l : s ⟶ s)
    (he : ∃ e : r ≅ s, f ≫ e.hom = e.hom ≫ l) :
    let I := Pseudofunctor.CoGrothendieck.ι Y V
    ∀ (d : I.obj s ≅ I.obj z), d.hom.base = 𝟙 V →
    ∀ (u : I.obj z ⟶ I.obj z), I.map l ≫ d.hom = d.hom ≫ u →
    ∀ t : Γ(V, ⊤), (∀ v, L.carrier.val.map (I.map f).op v = gammaSmul' L t v) →
    ∀ v, L.carrier.val.map u.op v = gammaSmul' L t v := by
  intro I d hd u hu t h
  obtain ⟨e,hb,hc⟩ := bigJFixed_vertical_square (Y := Y) (V := V) f l he d hd u hu
  have ht : e.hom.base.appTop.hom t = t := by
    have htop : e.hom.base.appTop = (𝟙 V : V ⟶ V).appTop :=
      congrArg (fun p : V ⟶ V => p.appTop) hb
    rw [htop,Scheme.Hom.id_appTop]
    rfl
  exact bigJFixed_square_smul L e (I.map f) u hc t t ht h

set_option quotPrecheck false
variable {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
variable (F : FppfSliceStack S)
local notation "X" => StackOver.ofSlice F.val F.property.1 F.property.2
local notation "π" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor
local notation "D" => (Over.forget S).op.toPseudofunctor
local notation "A" => trivialCoherentAction (yonedaGrp.obj G) F.val
local notation "P" => stackActionQuotientSlicePresentation G F A
attribute [local irreducible] stackActionQuotientSlicePresentation

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
/-- A fibre comparison with the included label computes the action of
the absolute label loop on sections of a bundle. -/
theorem bigJFixed_label_smul
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (r : (A).action ⟶ (π).comp Z)
    {j : Z ⟶ (D).comp (sliceExtension Z)}
    (hj : IsSliceInclusion.{1,0,0,1} Z j)
    {hG : IsGroupoidValued (sliceExtension Z)}
    {hS : (sliceExtension Z).IsStack Scheme.fppfTopology}
    (L : StackFiniteLocallyFreeModule (⟨sliceExtension Z,hG,hS⟩ : StackInGroupoids))
    (U : Over S) (x : F.val.obj ⟨op U⟩) :
    let J := inclFibre (F := Z) U.left U.hom
    let I := Pseudofunctor.CoGrothendieck.ι (sliceExtension Z) U.left
    let p := r ≫ (π).whiskerLeft j
    ∀ (g : U ⟶ G.X) {z : (sliceExtension Z).obj ⟨op U.left⟩} (f : z ⟶ z),
    (∃ e : z ≅ J.obj ((r.app ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)⟩).toFunctor.obj x),
       f ≫ e.hom = e.hom ≫ J.map (trivialActionLabelIso (yonedaGrp.obj G) F.val Z r U g x).hom) →
    ∀ t : Γ(U.left, ⊤), (∀ s, L.carrier.val.map (I.map f).op s = gammaSmul' L t s) →
      ∀ s, L.carrier.val.map (bigJFixed_label_loop (Y := sliceExtension Z) (H := G)
        («X» := F) U x g p).op s = gammaSmul' L t s := by
  intro J I p g z f hf t h
  obtain ⟨d,hd,hl⟩ := bigJFixed_label_inclusion (H := G) («X» := F) r hj U x
  exact bigJFixed_fibre_smul (Y := sliceExtension Z) (V := U.left) L f _ hf d hd _ (hl g) t h
end HodgeAtoms
