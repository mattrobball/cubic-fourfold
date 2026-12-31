module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf1
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf1

public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

universe u

/-- Reindexing an automorphism of the second line bundle given by multiplication by a base
function `t` gives multiplication by the pullback of `t`. -/
@[blueprint "relative_line_isomorphism_reindex_smul"]
theorem relativeLineIsomorphismReindex_globalSectionsSmul (C S : Scheme.{u}) (π : C ⟶ S)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf C) {T U : Over S} (g : U ⟶ T)
    (s : relativeLineIsomorphismFiber C S π M M T) (t : Γ(T.left, ⊤))
    (hs : Iso.hom s =
      ((Scheme.Modules.pullback (pullback.fst π T.hom)).obj M.obj).globalSectionsSmul
        ((pullback.snd π T.hom).appTop t)) :
    Iso.hom (relativeLineIsomorphismReindex C S π M M g s) =
      ((Scheme.Modules.pullback (pullback.fst π U.hom)).obj M.obj).globalSectionsSmul
        ((pullback.snd π U.hom).appTop (g.left.appTop t)) := by
  have conj : ∀ {A B : Scheme.{u}} (j : A ⟶ B) (X : B.Modules) (Y : A.Modules)
      (q : (Scheme.Modules.pullback j).obj X ≅ Y) (a : X ≅ X) (r : Γ(B, ⊤)),
      a.hom = X.globalSectionsSmul r →
      (q.symm ≪≫ (Scheme.Modules.pullback j).mapIso a ≪≫ q).hom =
        Y.globalSectionsSmul (j.appTop r) := by
    intro A B j X Y q a r ha
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, ha,
      Scheme.Modules.pullback_map_globalSectionsSmul,
      Scheme.Modules.globalSectionsSmul_naturality, Iso.inv_hom_id_assoc]
  have hsnd : pullback.map π U.hom π T.hom (𝟙 C) g.left (𝟙 S) (by simp) (by simp [g.w]) ≫
      pullback.snd π T.hom = pullback.snd π U.hom ≫ g.left := by
    simp [pullback.map]
  have happ : (pullback.map π U.hom π T.hom (𝟙 C) g.left (𝟙 S) (by simp) (by simp [g.w])).appTop
      ((pullback.snd π T.hom).appTop t) =
      (pullback.snd π U.hom).appTop (g.left.appTop t) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hsnd, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply]
  rw [← happ]
  exact conj _ _ _ _ s _ hs

/-- Reindexing relative line isomorphisms preserves composition. -/
@[blueprint "relative_line_isomorphism_reindex_trans"]
theorem relativeLineIsomorphismReindex_trans (C S : Scheme.{u}) (π : C ⟶ S)
    (L M N : TauCeti.AlgebraicGeometry.InvertibleSheaf C) {T U : Over S} (g : U ⟶ T)
    (e : relativeLineIsomorphismFiber C S π L M T)
    (e' : relativeLineIsomorphismFiber C S π M N T) :
    relativeLineIsomorphismReindex C S π L N g (Iso.trans e e') =
      Iso.trans (relativeLineIsomorphismReindex C S π L M g e)
        (relativeLineIsomorphismReindex C S π M N g e') := by
  have conj : ∀ {A B : Type (u + 1)} [Category.{u} A] [Category.{u} B] (F : A ⥤ B) {X Y Z : A}
      {X' Y' Z' : B} (qX : F.obj X ≅ X') (qY : F.obj Y ≅ Y') (qZ : F.obj Z ≅ Z')
      (a : X ≅ Y) (b : Y ≅ Z),
      qX.symm ≪≫ F.mapIso (a ≪≫ b) ≪≫ qZ =
        (qX.symm ≪≫ F.mapIso a ≪≫ qY) ≪≫ (qY.symm ≪≫ F.mapIso b ≪≫ qZ) := by
    intro A B _ _ F X Y Z X' Y' Z' qX qY qZ a b
    apply Iso.ext
    simp
  exact conj (Scheme.Modules.pullback _) _ _ _ e e'

/-- The restriction maps of the relative line-isomorphism functor are reindexing. -/
@[blueprint "relative_line_isomorphism_functor_map"]
theorem relativeLineIsomorphismFunctor_map (C S : Scheme.{u}) (π : C ⟶ S)
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf C) {T U : Over S} (g : U ⟶ T)
    (e : relativeLineIsomorphismFiber C S π L M T) :
    (relativeLineIsomorphismFunctor C S π L M).map g.op e =
      relativeLineIsomorphismReindex C S π L M g e := by
  rfl

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor
