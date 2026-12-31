module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackId pullbackObjUnitIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- The coherence chase for `pullbackFrameRestrict_chain`. -/
theorem frameChain_chase {ℬ 𝒞 𝒜 𝒜' 𝒳 𝒳' : Type*} [Category ℬ] [Category 𝒞] [Category 𝒜] [Category 𝒜']
    [Category 𝒳] [Category 𝒳'] {I : ℬ ⥤ 𝒞} {K : 𝒞 ⥤ 𝒳} {Aa : ℬ ⥤ 𝒜} {Q : 𝒜 ⥤ 𝒳} {G : 𝒳 ⥤ 𝒳'}
    {Q' : 𝒜' ⥤ 𝒳'} {J : 𝒜 ⥤ 𝒜'} {JA : ℬ ⥤ 𝒜'} {GK : 𝒞 ⥤ 𝒳'} {Y : ℬ ⥤ 𝒳} {Z : ℬ ⥤ 𝒳'} {Pp : 𝒜 ⥤ 𝒳'}
    (cki : I ⋙ K ≅ Y) (cqa : Aa ⋙ Q ≅ Y) (cgk : K ⋙ G ≅ GK) (cgki : I ⋙ GK ≅ Z) (cgy : Y ⋙ G ≅ Z)
    (cgq : Q ⋙ G ≅ Pp) (cpa : Aa ⋙ Pp ≅ Z) (cqj : J ⋙ Q' ≅ Pp) (cja : Aa ⋙ J ≅ JA) (cqja : JA ⋙ Q' ≅ Z)
    {T : ℬ} {D : 𝒞} {UA : 𝒜} {UA' : 𝒜'} {UX : 𝒳} {UX' : 𝒳'}
    (h1 : G.map (cki.hom.app T) ≫ cgy.hom.app T = cgk.hom.app (I.obj T) ≫ cgki.hom.app T)
    (h2 : G.map (cqa.hom.app T) ≫ cgy.hom.app T = cgq.hom.app (Aa.obj T) ≫ cpa.hom.app T)
    (h3 : Q'.map (cja.hom.app T) ≫ cqja.hom.app T = cqj.hom.app (Aa.obj T) ≫ cpa.hom.app T)
    (uq : Q.obj UA ⟶ UX) (uj : J.obj UA ⟶ UA') (ug : G.obj UX ⟶ UX') (uq' : Q'.obj UA' ⟶ UX')
    (up : Pp.obj UA ⟶ UX') (hu1 : cgq.hom.app UA ≫ up = G.map uq ≫ ug)
    (hu2 : cqj.hom.app UA ≫ up = Q'.map uj ≫ uq') (c0 : D ⟶ I.obj T) (t : Aa.obj T ⟶ UA) :
    GK.map c0 ≫ cgki.hom.app T ≫ cqja.inv.app T ≫ Q'.map (cja.inv.app T) ≫ Q'.map (J.map t) ≫
        Q'.map uj ≫ uq' =
      cgk.inv.app D ≫ G.map (K.map c0) ≫ G.map (cki.hom.app T) ≫ G.map (cqa.inv.app T) ≫
        G.map (Q.map t) ≫ G.map uq ≫ ug := by
  have n1 := cgk.inv.naturality c0
  have n2 := cgq.hom.naturality t
  have n3 := cqj.hom.naturality t
  simp only [Functor.comp_map] at n1 n2 n3
  have e1 : G.map (cki.hom.app T) = cgk.hom.app (I.obj T) ≫ cgki.hom.app T ≫ cgy.inv.app T := by
    rw [← reassoc_of% h1, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  have e2 : G.map (cqa.inv.app T) = cgy.hom.app T ≫ cpa.inv.app T ≫ cgq.inv.app (Aa.obj T) := by
    rw [← cancel_epi (G.map (cqa.hom.app T)), ← G.map_comp, Iso.hom_inv_id_app, reassoc_of% h2]
    simp
  have e3 : Q'.map (cja.inv.app T) = cqja.hom.app T ≫ cpa.inv.app T ≫ cqj.inv.app (Aa.obj T) := by
    rw [← cancel_epi (Q'.map (cja.hom.app T)), ← Q'.map_comp, Iso.hom_inv_id_app, reassoc_of% h3]
    simp
  have m2 : cgq.inv.app (Aa.obj T) ≫ G.map (Q.map t) ≫ G.map uq ≫ ug = Pp.map t ≫ up := by
    rw [← hu1, reassoc_of% n2, Iso.inv_hom_id_app_assoc]
  have m3 : cqj.inv.app (Aa.obj T) ≫ Q'.map (J.map t) ≫ Q'.map uj ≫ uq' = Pp.map t ≫ up := by
    rw [← hu2, reassoc_of% n3, Iso.inv_hom_id_app_assoc]
  rw [e3, e1, e2, ← reassoc_of% n1]
  simp only [Category.assoc, m2, m3, Iso.inv_hom_id_app_assoc, Functor.comp_obj]

/-- Associativity of the comparison of pullbacks, with all composites given by free names. -/
theorem pullbackComp_congr_assoc {X Y Z W : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    {p : X ⟶ Z} (hp : f ≫ g = p) {v : Y ⟶ W} (hv : g ≫ h = v) {w : X ⟶ W} (hw : f ≫ v = w)
    (hw' : p ≫ h = w) (M : W.Modules) :
    (pullback f).map ((pullbackComp g h ≪≫ pullbackCongr hv).hom.app M) ≫
        (pullbackComp f v ≪≫ pullbackCongr hw).hom.app M =
      (pullbackComp f g ≪≫ pullbackCongr hp).hom.app ((pullback h).obj M) ≫
        (pullbackComp p h ≪≫ pullbackCongr hw').hom.app M := by
  subst hp hv hw
  have := Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app f g h M
  simpa [pullbackCongr] using this

/-- The comparison of pullbacks for the structure sheaf, with the composite given by a free name. -/
theorem pullbackComp_congr_unit {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {p : X ⟶ Z} (hp : f ≫ g = p) :
    (pullbackComp f g ≪≫ pullbackCongr hp).hom.app (𝟙_ Z.Modules) ≫ (pullbackObjUnitIso p).hom =
      (pullback f).map (pullbackObjUnitIso g).hom ≫ (pullbackObjUnitIso f).hom := by
  subst hp
  have := Scheme.Modules.pullbackObjUnitIso_comp f g
  rw [← this]
  simp [pullbackCongr]

/-- The chain identifying a pulled-back determinant chart frame restricts along a further pullback. -/
theorem pullbackFrameRestrict_chain
    {X X' A A' C P : Scheme.{u}}
    (k : X ⟶ C) (i : C ⟶ P) (q : X ⟶ A) (a : A ⟶ P)
    (Q : X' ⟶ X) (J : A' ⟶ A) (q' : X' ⟶ A')
    (hqa : Q ≫ q = q' ≫ J)
    (sq : IsPullback k q i a)
    (sq' : IsPullback (Q ≫ k) q' i (J ≫ a))
    {T : P.Modules}
    (t : (pullback a).obj T ≅ 𝟙_ A.Modules)
    {D : C.Modules} (c0 : D ≅ (pullback i).obj T) :
    let t' : (pullback (J ≫ a)).obj T ≅ 𝟙_ A'.Modules := pullbackFrameRestrict J a t
    let e : (pullback k).obj D ≅ 𝟙_ X.Modules :=
      (pullback k).mapIso c0 ≪≫
        (pullbackComp k i).app T ≪≫ (pullbackCongr sq.w).app T ≪≫
        ((pullbackComp q a).app T).symm ≪≫ (pullback q).mapIso t ≪≫ pullbackObjUnitIso q
    let e' : (pullback (Q ≫ k)).obj D ≅ 𝟙_ X'.Modules :=
      (pullback (Q ≫ k)).mapIso c0 ≪≫
        (pullbackComp (Q ≫ k) i).app T ≪≫ (pullbackCongr sq'.w).app T ≪≫
        ((pullbackComp q' (J ≫ a)).app T).symm ≪≫ (pullback q').mapIso t' ≪≫
        pullbackObjUnitIso q'
    e' = pullbackFrameRestrict Q k e := by
  intro t' e e'
  apply Iso.ext
  have ha : Q ≫ q ≫ a = q' ≫ J ≫ a := by rw [← Category.assoc, hqa, Category.assoc]
  have r (f : X' ⟶ P) (g : X' ⟶ P) (h h' : f = g) : pullbackCongr h = pullbackCongr h' := rfl
  have key := frameChain_chase (pullbackComp k i ≪≫ pullbackCongr sq.w) (pullbackComp q a ≪≫ pullbackCongr rfl)
    (pullbackComp Q k ≪≫ pullbackCongr rfl) (pullbackComp (Q ≫ k) i ≪≫ pullbackCongr sq'.w)
    (pullbackComp Q (q ≫ a) ≪≫ pullbackCongr ha) (pullbackComp Q q ≪≫ pullbackCongr hqa)
    (pullbackComp (q' ≫ J) a ≪≫ pullbackCongr (Category.assoc _ _ _)) (pullbackComp q' J ≪≫ pullbackCongr rfl)
    (pullbackComp J a ≪≫ pullbackCongr rfl) (pullbackComp q' (J ≫ a) ≪≫ pullbackCongr rfl)
    (pullbackComp_congr_assoc Q k i rfl sq.w ha sq'.w T)
    (pullbackComp_congr_assoc Q q a hqa rfl ha (Category.assoc _ _ _) T)
    (pullbackComp_congr_assoc q' J a rfl rfl rfl (Category.assoc _ _ _) T)
    (pullbackObjUnitIso q).hom (pullbackObjUnitIso J).hom (pullbackObjUnitIso Q).hom
    (pullbackObjUnitIso q').hom (pullbackObjUnitIso (q' ≫ J)).hom (pullbackComp_congr_unit Q q hqa)
    (pullbackComp_congr_unit q' J rfl) c0.hom t.hom
  have hr {V W : Scheme.{u}} (f : V ⟶ W) : pullbackCongr (rfl : f = f) = Iso.refl _ := by
    simp [pullbackCongr]
  simp only [hr, Iso.trans_refl] at key
  simpa [t', e, e', pullbackFrameRestrict_eq] using key

end HodgeAtoms
