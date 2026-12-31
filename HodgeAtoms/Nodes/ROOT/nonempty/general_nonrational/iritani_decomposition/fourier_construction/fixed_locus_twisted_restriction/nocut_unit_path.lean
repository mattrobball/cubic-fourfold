module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricted_retract
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_descent
public import HodgeAtoms.Nodes.def.stack_layer.group_scheme_action_product_map.api
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.change_base
public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_fixed_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_image
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

open scoped MonObj
set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

private theorem pathVertical {S : Scheme.{0}} {T : Grp (Over S)} {U F X : StackOver S} {B D : StackInGroupoids.{0}}
    (hDM : IsDeligneMumford X.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hT : IsSplitTorusOver T) (q : StackOver.Hom U F)
    {g p : X.X.toSchPseudofunctor ⟶ B.toSchPseudofunctor} (ψ : g ≅ p)
    (a b : D.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) (hi : a.vcomp p = b.vcomp p)
    (m : (groupSchemeActionProduct T.X F).X.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (r : (groupSchemeActionProduct T.X F).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
    (hb : m.vcomp b = r) (ea : @Iso _ Pseudofunctor.StrongTrans.homCategory r (m.vcomp a))
    (hu : ∀ (V : Scheme.{0}) (y : (groupSchemeActionProduct T.X F).X.toSchPseudofunctor.obj ⟨op V⟩),
      y.fst.down.as = y.fst.down.as ≫ T.X.hom ≫ (MonObj.one (X := T.X)).left →
        ∃ e, cellAt ea.hom ⟨op V⟩ y = eqToHom e)
    (hs : ((groupSchemeActionProductMap T.X q).left.vcomp m).vcomp a =
          ((groupSchemeActionProductMap T.X q).left.vcomp m).vcomp b)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (y : (groupSchemeActionProduct T.X F).X.toSchPseudofunctor.obj V)
    (x : U.X.toSchPseudofunctor.obj V) (u : y.snd ≅ (q.left.app V).toFunctor.obj x) :
    let c : @Iso _ Pseudofunctor.StrongTrans.homCategory (b.vcomp g) (a.vcomp g) := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) b ψ ≪≫ eqToIso hi.symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a ψ.symm
    let ep := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hb.symm
    (g.app V).toFunctor.map (cellAt ep.inv V y) =
      cellAt c.hom V ((m.app V).toFunctor.obj y) ≫
        (g.app V).toFunctor.map (cellAt ea.inv V y) := by
  exact bigJFixed_path_image (B := B) (D := D) hDM hSep hT q ψ a b hi m r hb ea hu hs V.as.unop y x u

/-- The fixed retract is compatible with the prestable presentation on a
strictly fixed family, by uniqueness of the normalized fixing cell. -/
theorem bigJFixed_nocut_unit_path {S : Scheme.{0}} {G T : Grp (Over S)}
    (F X : StackOver S) (i : StackOver.Hom F X)
    (a : StackInGroupoids.Hom (groupSchemeActionProduct T.X X).X X.X)
    {aX : StackInGroupoids.Hom (groupSchemeActionProduct T.X X).X X.X}
    (m : StackInGroupoids.Hom (groupSchemeActionProduct T.X F).X (groupSchemeActionProduct T.X X).X)
    (hb : m.vcomp (groupSchemeActionProjectionPseudofunctor T.X X) =
      (groupSchemeActionProjectionPseudofunctor T.X F).vcomp i.left)
    (fix : Cell((groupSchemeActionProduct T.X F).X,X.X;
      (groupSchemeActionProjectionPseudofunctor T.X F).vcomp i.left,
      m.vcomp aX))
    (θX : Cell((groupSchemeActionProduct T.X X).X,X.X;aX,a))

    (ρ : G.X ⟶ T.X) {U : StackOver S} {B : StackInGroupoids.{0}}
    (q : StackOver.Hom U F)
    (s : StackInGroupoids.Hom F.X (groupSchemeActionProduct G.X F).X)
    (u : Cell(F.X,F.X;s.vcomp (groupSchemeActionProjectionPseudofunctor G.X F),
      𝟙 F.X.toSchPseudofunctor))
    {g p : StackInGroupoids.Hom X.X B}
    (ψ : Cell(X.X,B;g,p))
    (hi : a.vcomp p = (groupSchemeActionProjectionPseudofunctor T.X X).vcomp p)
    (hDM : IsDeligneMumford X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hT : IsSplitTorusOver T)
    (hu : ∀ (V : Scheme.{0}) (y : (groupSchemeActionProduct T.X F).X.toSchPseudofunctor.obj ⟨op V⟩),
      y.fst.down.as = y.fst.down.as ≫ T.X.hom ≫ (MonObj.one (X := T.X)).left →
        ∃ e, cellAt (fix ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
          m θX).hom ⟨op V⟩ y = eqToHom e)
    (hs : ((groupSchemeActionProductMap T.X q).left.vcomp m).vcomp a =
          ((groupSchemeActionProductMap T.X q).left.vcomp m).vcomp
            (groupSchemeActionProjectionPseudofunctor T.X X)) :
    let c : Cell((groupSchemeActionProduct T.X X).X,B;
        (groupSchemeActionProjectionPseudofunctor T.X X).vcomp g, a.vcomp g) :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (groupSchemeActionProjectionPseudofunctor T.X X) ψ ≪≫
      eqToIso hi.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a ψ.symm
    let k := groupSchemeActionProductChangeGroup ρ F
    let b₀ := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
      hb.symm
    let z₀ := fix ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) m θX
    ∀ V (x : U.X.toSchPseudofunctor.obj V),
      let y := (k.app V).toFunctor.obj ((s.app V).toFunctor.obj ((q.left.app V).toFunctor.obj x))
      (g.app V).toFunctor.map (cellAt b₀.inv V y) =
        cellAt c.hom V ((m.app V).toFunctor.obj y) ≫ (g.app V).toFunctor.map (cellAt z₀.inv V y) := by
  dsimp only
  intro V x
  obtain ⟨e⟩ := bigJFixed_section_image (G := G) (T := T) F ρ s u V
    ((q.left.app V).toFunctor.obj x)
  have last := pathVertical (T := T) (U := U) (X := X) (F := F)
    (g := g) (p := p) (B := B) (D := (groupSchemeActionProduct T.X X).X)
    hDM hSep hT q ψ a (groupSchemeActionProjectionPseudofunctor T.X X) hi
    m ((groupSchemeActionProjectionPseudofunctor T.X F).vcomp i.left)
    hb
    (fix ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) m θX)
    hu hs V (((groupSchemeActionProductChangeGroup ρ F).app V).toFunctor.obj
      ((s.app V).toFunctor.obj ((q.left.app V).toFunctor.obj x))) x e
  exact last
end HodgeAtoms.Stack
