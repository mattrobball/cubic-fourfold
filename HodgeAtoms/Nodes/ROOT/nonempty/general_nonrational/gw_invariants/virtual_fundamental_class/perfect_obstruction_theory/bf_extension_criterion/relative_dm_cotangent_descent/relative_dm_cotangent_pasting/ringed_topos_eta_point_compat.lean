module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_counit_base_change_of_eta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.ringedEtaCompat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import TauCeti.CategoryTheory.Adjunction.Mates

/-! # Ring compatibility whiskered on the right, and point equations from cells

Step 2 of assessment #1115: ring compatibility of a map of inverse images
passes to whiskering on the right; pulled-back ring sections along two
geometric morphisms related by such a map agree when the transposes are
intertwined by the conjugate; and the square base-ring pulled-back sections
for a projection agree with those of a common target when the two cell
composites coincide. -/

public section

open CategoryTheory CategoryTheory.Sheaf Opposite

universe w

namespace CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false in
/-- Ring compatibility of a map of inverse images is stable under whiskering
on the right by the inverse image of a postcomposed ringed-topos morphism. -/
theorem ringedEtaCompat_whiskerRight {C D B : Type w} [Category.{w} C] [Category.{w} D]
    [Category.{w} B] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {H : GrothendieckTopology B} {R : Sheaf J CommRingCat.{w}}
    {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f f' : RingedToposMorphism R S) (j : RingedToposMorphism S T)
    (η : f.geometric.L ⟶ f'.geometric.L)
    (hη : (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f'.geometric).homEquiv R S
          f'.structureMap) ≫
      (conjugateEquiv f'.geometric.adj f.geometric.adj η).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap)) :
    (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction
          (f'.comp j).geometric).homEquiv R T (f'.comp j).structureMap) ≫
      (conjugateEquiv (f'.comp j).geometric.adj (f.comp j).geometric.adj
          (Functor.whiskerRight η j.geometric.L :
            (f.comp j).geometric.L ⟶ (f'.comp j).geometric.L)).app
        ((sheafCompose H (forget CommRingCat.{w})).obj T) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction
          (f.comp j).geometric).homEquiv R T (f.comp j).structureMap) := by
  have hconj : conjugateEquiv (f'.comp j).geometric.adj (f.comp j).geometric.adj
      (Functor.whiskerRight η j.geometric.L :
        (f.comp j).geometric.L ⟶ (f'.comp j).geometric.L) =
      (Functor.whiskerLeft j.geometric.R
          (conjugateEquiv f'.geometric.adj f.geometric.adj η) :
        (f'.comp j).geometric.R ⟶ (f.comp j).geometric.R) :=
    conjugateEquiv_whiskerRight f'.geometric.adj f.geometric.adj j.geometric.adj η
  have hnat : f'.geometric.R.map ((sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction j.geometric).homEquiv S T
          j.structureMap)) ≫
      (conjugateEquiv f'.geometric.adj f.geometric.adj η).app
        (j.geometric.R.obj ((sheafCompose H (forget CommRingCat.{w})).obj T)) =
      (conjugateEquiv f'.geometric.adj f.geometric.adj η).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) ≫
        f.geometric.R.map ((sheafCompose K (forget CommRingCat.{w})).map
          ((RingedToposMorphism.ringedInverseDirectAdjunction j.geometric).homEquiv S T
            j.structureMap)) :=
    (conjugateEquiv f'.geometric.adj f.geometric.adj η).naturality _
  rw [hconj, ringedDirectImage_adjMap_laws.2.1 f' j, ringedDirectImage_adjMap_laws.2.1 f j,
    Functor.whiskerLeft_app, Category.assoc, hnat, ← Category.assoc]
  exact congrArg (· ≫ _) hη

end CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- If the transpose of `a'` followed by the conjugate of `η` is the transpose
of `a`, then the pulled-back ring sections along `g'` at the image point
`η p` agree with those along `g` at `p`. -/
theorem cotangentPulledBackRingSections_conjugate_eq {C D : Type w} [SmallCategory C]
    [SmallCategory D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {A : Sheaf J CommRingCat.{w}} {A' : Sheaf K CommRingCat.{w}}
    {g g' : GeometricMorphism J K} (η : g.L ⟶ g'.L)
    (a : (Sheaf.ringedInverseImage g).obj A ⟶ A')
    (a' : (Sheaf.ringedInverseImage g').obj A ⟶ A')
    (h : (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction g').homEquiv A A' a') ≫
      (conjugateEquiv g'.adj g.adj η).app
        ((sheafCompose K (forget CommRingCat.{w})).obj A') =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A A' a))
    {V : C} {U : D}
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) :
    cotangentPulledBackRingSections g' a'
        ((η.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).hom.app (op U) p) =
      cotangentPulledBackRingSections g a p := by
  ext z
  rw [← pulledBackRingSections_eval g' a' _ z, ← pulledBackRingSections_eval g a p z]
  have hℓ : ∀ {X X' : Sheaf J (Type w)} (φ : X ⟶ X') (s : X.obj.obj (op V)),
      ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V) X').symm
          (yonedaEquiv.symm (φ.hom.app (op V) s)) =
        ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V) X).symm
          (yonedaEquiv.symm s) ≫ φ := by
    intro X X' φ s
    erw [← yonedaEquiv_symm_naturality_right]
    exact (sheafificationAdjunction J (Type w)).homEquiv_naturality_right_symm _ _
  have hsec : ((conjugateEquiv g'.adj g.adj η).app
        ((sheafCompose K (forget CommRingCat.{w})).obj A')).hom.app (op V)
        (((RingedToposMorphism.ringedInverseDirectAdjunction g').homEquiv A A' a').hom.app
          (op V) z) =
      (((RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A A' a).hom.app
        (op V)) z := by
    have hz := congrArg (fun m => m.hom.app (op V) z) h
    exact hz
  have hℓc : ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V)
        (g'.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj A'))).symm
        (yonedaEquiv.symm
          (((RingedToposMorphism.ringedInverseDirectAdjunction g').homEquiv A A' a').hom.app
            (op V) z)) ≫
      (conjugateEquiv g'.adj g.adj η).app
        ((sheafCompose K (forget CommRingCat.{w})).obj A') =
    ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V)
        (g.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj A'))).symm
        (yonedaEquiv.symm
          (((RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A A' a).hom.app
            (op V) z)) := by
    rw [← hℓ, hsec]
  have hmap : η.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V)) ≫
      (g'.L.map (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V)
          ((sheafCompose J (forget CommRingCat.{w})).obj A)).symm (yonedaEquiv.symm z)) ≫
        (sheafCompose K (forget CommRingCat.{w})).map a') =
      g.L.map (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V)
          ((sheafCompose J (forget CommRingCat.{w})).obj A)).symm (yonedaEquiv.symm z)) ≫
        (sheafCompose K (forget CommRingCat.{w})).map a := by
    apply (g.adj.homEquiv _ _).injective
    rw [← Adjunction.homEquiv_conjugateEquiv, pulledBackRingSections_eval_map_public g' a' z,
      Equiv.apply_symm_apply, hℓc, pulledBackRingSections_eval_map_public g a z,
      Equiv.apply_symm_apply]
  have hv := congrArg (fun m => m.hom.app (op U) p) hmap
  exact hv

set_option backward.isDefEq.respectTransparency false in
/-- The square pulled-back ring sections for a projection `π` at a point agree
with those of the common target `S` at the image point, when the cell
composites for `η` and `ζ` agree and `ζ` is ring compatible. -/
theorem cotangentPulledBackRingSections_squareBaseRingMap_of_cells
    {Cm C' M Mm : Type w} [SmallCategory Cm] [SmallCategory C'] [SmallCategory M]
    [SmallCategory Mm] {Jm : GrothendieckTopology Cm} {J' : GrothendieckTopology C'}
    {Mt : GrothendieckTopology M} {Mmt : GrothendieckTopology Mm}
    {B : Sheaf Jm CommRingCat.{w}} {Bm : Sheaf J' CommRingCat.{w}}
    {T : Sheaf Mt CommRingCat.{w}} {Tm : Sheaf Mmt CommRingCat.{w}}
    (F : RingedToposMorphism T B) (Fm : RingedToposMorphism Tm Bm)
    (π S : RingedToposMorphism B Bm) (κ S_T : RingedToposMorphism T Tm)
    (dπ : RingedToposMorphism.Iso (F.comp π) (κ.comp Fm))
    (eS : RingedToposMorphism.Iso (F.comp S) (S_T.comp Fm))
    (η : π.geometric.L ⟶ S.geometric.L) (ζ : κ.geometric.L ⟶ S_T.geometric.L)
    (hζ : (sheafCompose Mt (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction S_T.geometric).homEquiv T Tm
          S_T.structureMap) ≫
      (conjugateEquiv S_T.geometric.adj κ.geometric.adj ζ).app
        ((sheafCompose Mmt (forget CommRingCat.{w})).obj Tm) =
      (sheafCompose Mt (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction κ.geometric).homEquiv T Tm
          κ.structureMap))
    (hsq : dπ.toGeometricIso.alpha.hom ≫ Functor.whiskerRight ζ Fm.geometric.L =
      Functor.whiskerLeft F.geometric.L η ≫ eS.toGeometricIso.alpha.hom) :
    ∀ {V : Cm} {U : C'}
      (p : (π.geometric.L.obj ((presheafToSheaf Jm (Type w)).obj (yoneda.obj V))).obj.obj
        (op U)),
      cotangentPulledBackRingSections S.geometric
          (RingedToposMorphism.squareBaseRingMap F Fm S_T S eS).1
          ((η.app ((presheafToSheaf Jm (Type w)).obj (yoneda.obj V))).hom.app (op U) p) =
        cotangentPulledBackRingSections π.geometric
          (RingedToposMorphism.squareBaseRingMap F Fm κ π dπ).1 p := by
  intro V U p
  have htr : ∀ {C₁ D₁ : Type w} [SmallCategory C₁] [SmallCategory D₁]
      {J₁ : GrothendieckTopology C₁} {K₁ : GrothendieckTopology D₁}
      {R₁ : Sheaf J₁ CommRingCat.{w}} {S₁ : Sheaf K₁ CommRingCat.{w}}
      (g₁ : GeometricMorphism J₁ K₁) (a₁ : (Sheaf.ringedInverseImage g₁).obj R₁ ⟶ S₁),
      (sheafCompose J₁ (forget CommRingCat.{w})).map
          ((RingedToposMorphism.ringedInverseDirectAdjunction g₁).homEquiv R₁ S₁ a₁) =
        g₁.adj.homEquiv ((sheafCompose J₁ (forget CommRingCat.{w})).obj R₁)
          ((sheafCompose K₁ (forget CommRingCat.{w})).obj S₁)
          ((sheafCompose K₁ (forget CommRingCat.{w})).map a₁) := by
    intro C₁ D₁ _ _ J₁ K₁ R₁ S₁ g₁ a₁
    have hid1 : (RingedToposMorphism.underlyingInverseImageIdentification g₁).hom.app R₁ =
        𝟙 _ := rfl
    have hid2 : (RingedToposMorphism.underlyingDirectImageIdentification g₁).inv.app S₁ =
        𝟙 _ := rfl
    have hag := (RingedToposMorphism.ringedHomEquivalenceUnderlyingAgreement g₁ R₁ S₁).1 a₁
    erw [hid1, hid2, Category.comp_id, Category.id_comp] at hag
    exact hag
  have hζ' : ζ.app ((sheafCompose Mt (forget CommRingCat.{w})).obj T) ≫
      (sheafCompose Mmt (forget CommRingCat.{w})).map S_T.structureMap =
      (sheafCompose Mmt (forget CommRingCat.{w})).map κ.structureMap := by
    apply (κ.geometric.adj.homEquiv _ _).injective
    rw [← Adjunction.homEquiv_conjugateEquiv, ← htr S_T.geometric S_T.structureMap,
      ← htr κ.geometric κ.structureMap]
    exact hζ
  have hsqT := congrArg
    (fun θ => θ.app ((sheafCompose Mt (forget CommRingCat.{w})).obj T)) hsq
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at hsqT
  have hsqF := squareBaseRingMap_forget F Fm κ π dπ
  have hsqS := squareBaseRingMap_forget F Fm S_T S eS
  have hstar : (sheafCompose Jm (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction S.geometric).homEquiv
          ((Sheaf.ringedInverseImage F.geometric).obj T)
          ((Sheaf.ringedInverseImage Fm.geometric).obj Tm)
          (RingedToposMorphism.squareBaseRingMap F Fm S_T S eS).1) ≫
      (conjugateEquiv S.geometric.adj π.geometric.adj η).app
        ((sheafCompose J' (forget CommRingCat.{w})).obj
          ((Sheaf.ringedInverseImage Fm.geometric).obj Tm)) =
      (sheafCompose Jm (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction π.geometric).homEquiv
          ((Sheaf.ringedInverseImage F.geometric).obj T)
          ((Sheaf.ringedInverseImage Fm.geometric).obj Tm)
          (RingedToposMorphism.squareBaseRingMap F Fm κ π dπ).1) := by
    rw [htr S.geometric _, htr π.geometric _, hsqS, hsqF,
      Adjunction.homEquiv_conjugateEquiv]
    congr 1
    rw [← Category.assoc]
    erw [← hsqT]
    rw [Category.assoc, ← Fm.geometric.L.map_comp, hζ']
  exact cotangentPulledBackRingSections_conjugate_eq η _ _ hstar p

end HodgeAtoms.Stack
