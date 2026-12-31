module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_cartesian_epi

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules

namespace HodgeAtoms

local notation "pback" => Scheme.Modules.pullback

universe u

/-- A cancellation in any category used for the Rees side of the exceptional bundle
normalization: an isomorphism `k` applied as `k.inv` then `k.hom` cancels, and `F` maps a
composite to the composite of the images. -/
theorem reesSideCancel {C D : Type*} [Category C] [Category D] (F : D ⥤ C)
    {A R₁ R₂ R₃ N Q K : C} {U' V' W' : D} (a : A ⟶ F.obj U') (s : U' ⟶ V')
    (m : V' ⟶ W') {c : F.obj W' ⟶ R₁} {E : R₁ ⟶ R₂} {ci : R₂ ⟶ R₃} {q : R₃ ⟶ N}
    {x y : N = Q} (k : K ≅ Q) :
    a ≫ F.map s ≫ (F.map m ≫ c ≫ E ≫ ci ≫ (q ≫ eqToHom x) ≫ k.inv) ≫ k.hom ≫ 𝟙 Q =
      a ≫ F.map (s ≫ m) ≫ c ≫ E ≫ ci ≫ q ≫ eqToHom y := by
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A chain identity in any category used to assemble the exceptional bundle normalization:
a composite ending in `eqToHom h`, followed by the forward map of an isomorphism chain
starting with `eqToIso h.symm`, is the composite followed by the forward maps of the chain. -/
theorem reesSerreChain {C : Type*} [Category C]
    {A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ M Y₁ Y₂ Y₃ Y₄ Y₅ : C}
    {a₁ : A₁ ⟶ A₂} {a₂ : A₂ ⟶ A₃} {a₃ : A₃ ⟶ A₄} {a₄ : A₄ ⟶ A₅} {a₅ : A₅ ⟶ A₆}
    {a₆ : A₆ ⟶ A₇} {a₇ : A₇ ⟶ A₈} {h : A₈ = M} {I₁ : A₈ ≅ Y₁} {I₂ : Y₁ ≅ Y₂}
    {I₃ : Y₂ ≅ Y₃} {I₄ : Y₄ ≅ Y₃} {I₅ : Y₄ ≅ Y₅} :
    (a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅ ≫ a₆ ≫ a₇ ≫ eqToHom h) ≫
        (eqToIso h.symm ≪≫ I₁ ≪≫ I₂ ≪≫ I₃ ≪≫ I₄.symm ≪≫ I₅).hom =
      a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅ ≫ a₆ ≫ a₇ ≫ I₁.hom ≫ I₂.hom ≫ I₃.hom ≫ I₄.inv ≫ I₅.hom := by
  subst h
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_hom, Iso.symm_hom, eqToHom_refl,
    Category.comp_id, Category.assoc]

/-- Rees side of the exceptional bundle normalization, for any cartesian square of closed
immersions `j : X ⟶ Bl`, `i : Z ⟶ Y` over `πC : X ⟶ Z`, `πB : Bl ⟶ Y`: the quotient built from
`s : e^* G ⟶ conormal i`, the cartesian conormal map and the conormal identification of `j`
equals the chain through the canonical pullback isomorphisms, the identification of the
conormal of `i` with the pullback of its ideal, an ideal `I = ker i` with an isomorphism
`w : I ≅ T`, and the ideal pullback map along `πB`, followed by the identification `hM`. -/
theorem exceptionalBundleNormalizationRees {X Z Y Bl B : Scheme.{u}} (i : Z ⟶ Y) (j : X ⟶ Bl)
    [IsClosedImmersion i] [IsClosedImmersion j] (πC : X ⟶ Z) (πB : Bl ⟶ Y)
    (sq : IsPullback j πC πB i) (e : Z ⟶ B) (G : B.Modules)
    (s : (pback e).obj G ⟶ (Scheme.Hom.conormal i).obj) (I : Y.IdealSheafData)
    (hI : i.ker = I) {T : Y.Modules} (w : I.sheaf ≅ T) {Lobj : Bl.Modules}
    (hL : j.ker.sheaf = Lobj) (hM : (pback j).obj (I.comap πB).sheaf = (pback j).obj Lobj) :
    (pullbackComp πC e).inv.app G ≫ (pback πC).map s ≫ Stack.conormalCartesianMap sq ≫
      (Scheme.Hom.conormalObjIsoPullbackKer j).hom ≫ (pback j).map (eqToHom hL) =
    (pullbackComp πC e).inv.app G ≫
      (pback πC).map (s ≫ (Scheme.Hom.conormalObjIsoPullbackKer i).hom) ≫
      (pullbackComp πC i).hom.app i.ker.sheaf ≫ (pullbackCongr sq.w.symm).hom.app i.ker.sheaf ≫
      (pullbackComp j πB).inv.app i.ker.sheaf ≫
      (pback j).map ((pback πB).map
        (eqToHom (congrArg Scheme.IdealSheafData.sheaf hI) ≫ w.hom)) ≫
      (pback j).map ((pback πB).map w.inv ≫ I.pullbackSheafHom πB) ≫ eqToHom hM := by
  subst hI hL
  have hw : (pback πB).map (eqToHom (congrArg Scheme.IdealSheafData.sheaf
        (rfl : i.ker = i.ker)) ≫ w.hom) ≫ (pback πB).map w.inv ≫ i.ker.pullbackSheafHom πB =
      i.ker.pullbackSheafHom πB := by
    rw [← Functor.map_comp_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← Functor.map_comp_assoc (pback j), hw, Stack.conormalCartesianMap_eq]
  simp only [Functor.map_comp, eqToHom_refl, CategoryTheory.Functor.map_id, eqToHom_map]
  exact reesSideCancel (pback πC) ((pullbackComp πC e).inv.app G) s
    (Scheme.Hom.conormalObjIsoPullbackKer i).hom (Scheme.Hom.conormalObjIsoPullbackKer j)

/-- The Rees quotient of the exceptional bundle normalization is an epimorphism, for any
cartesian square of closed immersions and any isomorphism `split : e^* G ≅ conormal i`. -/
theorem exceptionalBundleNormalizationRees_epi {X Z Y Bl B : Scheme.{u}} (i : Z ⟶ Y)
    (j : X ⟶ Bl) [IsClosedImmersion i] [IsClosedImmersion j] (πC : X ⟶ Z) (πB : Bl ⟶ Y)
    (sq : IsPullback j πC πB i) (e : Z ⟶ B) (G : B.Modules)
    (split : (pback e).obj G ≅ (Scheme.Hom.conormal i).obj) {Lobj : Bl.Modules}
    (hL : j.ker.sheaf = Lobj) :
    Epi ((pullbackComp πC e).inv.app G ≫ (pback πC).map split.hom ≫
      Stack.conormalCartesianMap sq ≫ (Scheme.Hom.conormalObjIsoPullbackKer j).hom ≫
      (pback j).map (eqToHom hL)) := by
  have h1 : Epi ((pullbackComp πC e).inv.app G) :=
    inferInstanceAs (Epi ((pullbackComp πC e).app G).inv)
  have h2 : Epi ((pback πC).map split.hom) := inferInstanceAs (Epi ((pback πC).mapIso split).hom)
  have h4 : Epi ((pback j).map (eqToHom hL)) :=
    inferInstanceAs (Epi ((pback j).mapIso (eqToIso hL)).hom)
  have h3 : Epi (Scheme.Hom.conormalObjIsoPullbackKer j).hom :=
    @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom _)
  exact epi_comp' h1 (epi_comp' h2 (epi_comp' (Stack.conormalCartesianMap_epi sq)
    (epi_comp' h3 h4)))

end HodgeAtoms
