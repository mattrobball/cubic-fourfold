module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.folded_clause_defs

/-! The unit and zero clauses are carried along a square of functors. Everything is stated for
arbitrary categories and functors, so that a concrete use is one application. -/

public section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅

section pasting
variable {E : Type u₁} [Category.{v₁} E] {E' : Type u₂} [Category.{v₂} E']
    {F : Type u₃} [Category.{v₃} F] {F' : Type u₄} [Category.{v₄} F']
    {D : Type u₅} [Category.{v₅} D]
    {qA qS : E' ⥤ E} (T : E ⥤ F) (S : E' ⥤ F') {qA' qS' : F' ⥤ F}

theorem clauseProjection_postcompose (τ : qS ⋙ T ≅ S ⋙ qS') {x w : E'} {z : E} {w' : F'}
    {u : x ⟶ w} {r : qS.obj x ⟶ z} {s : z ⟶ qS.obj w} (j : S.obj w ⟶ w')
    (h : qS.map u = r ≫ s) {s' : T.obj z ⟶ qS'.obj w'}
    (hs : T.map s ≫ τ.hom.app w ≫ qS'.map j = s') :
    qS'.map (S.map u ≫ j) = (τ.inv.app x ≫ T.map r) ≫ s' := by
  have n := τ.inv.naturality u
  simp only [Functor.comp_map] at n
  have e := τ.inv_hom_id_app w
  simp only [Functor.comp_obj] at e
  subst hs
  rw [Category.assoc, ← T.map_comp_assoc, ← h, Functor.map_comp, ← reassoc_of% n]
  erw [reassoc_of% e]

theorem clauseUnit_postcompose (α : qA ⋙ T ≅ S ⋙ qA') {x w : E'} {z y : E} {w' : F'}
    {u : x ⟶ w} {f : z ⟶ y} {κ : y ⟶ qA.obj x} {e : z ⟶ qA.obj w} (j : S.obj w ⟶ w')
    (h : f ≫ κ ≫ qA.map u = e) {e' : T.obj z ⟶ qA'.obj w'}
    (he : T.map e ≫ α.hom.app w ≫ qA'.map j = e') :
    T.map f ≫ (T.map κ ≫ α.hom.app x) ≫ qA'.map (S.map u ≫ j) = e' := by
  have n := α.hom.naturality u
  simp only [Functor.comp_map] at n
  subst he h
  simp only [Functor.map_comp, Category.assoc, reassoc_of% n]

theorem clauseZero_postcompose (α : qA ⋙ T ≅ S ⋙ qA') {zs : D ⥤ E} {zs' : D ⥤ F}
    (γ : zs ⋙ T ≅ zs') {x w : E'} {z y : E} {w' : F'} {a b : D} {b' : D}
    {u : x ⟶ w} {κ : y ⟶ qA.obj x} {g : qA.obj w ⟶ zs.obj b}
    {f : y ⟶ z} {k : z ⟶ zs.obj a} {l : a ⟶ b} (j : S.obj w ⟶ w') (o : b ⟶ b')
    (h : κ ≫ qA.map u ≫ g = f ≫ k ≫ zs.map l) {g' : qA'.obj w' ⟶ zs'.obj b'}
    (hg : T.map g ≫ γ.hom.app b ≫ zs'.map o = α.hom.app w ≫ qA'.map j ≫ g') :
    (T.map κ ≫ α.hom.app x) ≫ qA'.map (S.map u ≫ j) ≫ g' =
      T.map f ≫ (T.map k ≫ γ.hom.app a) ≫ zs'.map (l ≫ o) := by
  have n := α.hom.naturality u
  have n' := γ.hom.naturality l
  simp only [Functor.comp_map] at n n'
  have h' := T.congr_map h =≫ (γ.hom.app b ≫ zs'.map o)
  simp only [Functor.map_comp, Category.assoc, hg, reassoc_of% n, reassoc_of% n'] at h'
  simpa only [Functor.map_comp, Category.assoc] using h'

theorem clauseWhisker_hom_app {P : Type*} [Category* P] {M : Type*} [Category* M]
    {a : P ⥤ M} {m : M ⥤ E} {d : P ⥤ E'} (κ : a ⋙ m ≅ d ⋙ qA) (α : qA ⋙ T ≅ S ⋙ qA') (t : P) :
    ((Functor.associator a m T).symm ≪≫ Functor.isoWhiskerRight κ T ≪≫
        Functor.associator d qA T ≪≫ Functor.isoWhiskerLeft d α ≪≫
        (Functor.associator d S qA').symm).hom.app t =
      T.map (κ.hom.app t) ≫ α.hom.app (d.obj t) := by
  simp

theorem clauseWhisker_inv_app {P : Type*} [Category* P] {M : Type*} [Category* M]
    {a : P ⥤ M} {m : M ⥤ E} {d : P ⥤ E'} (κ : a ⋙ m ≅ d ⋙ qA) (α : qA ⋙ T ≅ S ⋙ qA') (t : P) :
    ((Functor.associator a m T).symm ≪≫ Functor.isoWhiskerRight κ T ≪≫
        Functor.associator d qA T ≪≫ Functor.isoWhiskerLeft d α ≪≫
        (Functor.associator d S qA').symm).inv.app t =
      α.inv.app (d.obj t) ≫ T.map (κ.inv.app t) := by
  simp

theorem clauseWhisker_zero_app {P : Type*} [Category* P] {M : Type*} [Category* M]
    {a : P ⥤ M} {m : M ⥤ E} {c : P ⥤ D} {zs : D ⥤ E} {zs' : D ⥤ F}
    (κ : a ⋙ m ≅ c ⋙ zs) (γ : zs ⋙ T ≅ zs') (t : P) :
    ((Functor.associator a m T).symm ≪≫ Functor.isoWhiskerRight κ T ≪≫
        Functor.associator c zs T ≪≫ Functor.isoWhiskerLeft c γ).hom.app t =
      T.map (κ.hom.app t) ≫ γ.hom.app (c.obj t) := by
  simp

theorem clauseWhisker_projection_app {P : Type*} [Category* P] {a : P ⥤ D} {m : P ⥤ E}
    {p : E ⥤ D} {p' : F ⥤ D} (κ : a ≅ m ⋙ p) (ϖ : p ≅ T ⋙ p') (t : P) :
    (κ ≪≫ Functor.isoWhiskerLeft m ϖ ≪≫ (Functor.associator m T p').symm).hom.app t =
      κ.hom.app t ≫ ϖ.hom.app (m.obj t) := by
  simp

end pasting

section gen
variable {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {baseMap : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {A : Cones.PointedContractingA1Action X N π baseMap}
    {E : Type u₁} [Category.{v₁} E] {E' : Type u₂} [Category.{v₂} E']
    {F : Type u₃} [Category.{v₃} F] {F' : Type u₄} [Category.{v₄} F']
    {D : Type u₅} [Category.{v₅} D]
    {m : N.toSchPseudofunctor.CoGrothendieck ⥤ E}
    {d : (Cones.actionDomain X N π baseMap).CoGrothendieck ⥤ E'}
    {qA qS : E' ⥤ E} {sec : E → E'} {σ : ∀ y : E, y ⟶ qS.obj (sec y)}

/-- The unit clause is carried along a square of functors. -/
theorem UnitClauseFor.postcompose
    {η : ∀ y : E, y ⟶ qA.obj (sec y)}
    {κA : map A.action ⋙ m ≅ d ⋙ qA}
    {κS : map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} _ π) ⋙ m ≅ d ⋙ qS}
    (h : UnitClauseFor (A := A) m d qA qS sec σ η κA κS)
    (T : E ⥤ F) (S : E' ⥤ F') {qA' qS' : F' ⥤ F} {sec' : F → F'}
    {σ' : ∀ y : F, y ⟶ qS'.obj (sec' y)} {η' : ∀ y : F, y ⟶ qA'.obj (sec' y)}
    (α : qA ⋙ T ≅ S ⋙ qA') (τ : qS ⋙ T ≅ S ⋙ qS')
    (j : ∀ z : E, S.obj (sec z) = sec' (T.obj z))
    (hσ : ∀ z, T.map (σ z) ≫ τ.hom.app (sec z) ≫ qS'.map (eqToIso (j z)).hom = σ' (T.obj z))
    (hη : ∀ z, T.map (η z) ≫ α.hom.app (sec z) ≫ qA'.map (eqToIso (j z)).hom = η' (T.obj z)) :
    UnitClauseFor (A := A) (m ⋙ T) (d ⋙ S) qA' qS' sec' σ' η'
      ((Functor.associator _ m T).symm ≪≫ Functor.isoWhiskerRight κA T ≪≫
        Functor.associator d qA T ≪≫ Functor.isoWhiskerLeft d α ≪≫
        (Functor.associator d S qA').symm)
      ((Functor.associator _ m T).symm ≪≫ Functor.isoWhiskerRight κS T ≪≫
        Functor.associator d qS T ≪≫ Functor.isoWhiskerLeft d τ ≪≫
        (Functor.associator d S qS').symm) := by
  constructor
  intro U y
  obtain ⟨u, h₁, h₂⟩ := h.out U y
  refine ⟨S.mapIso u ≪≫
    eqToIso (j (m.obj ((ι N.toSchPseudofunctor U).obj y))), ?_, ?_⟩
  · exact (clauseProjection_postcompose T S τ (eqToIso (j _)).hom h₁ (hσ _)).trans
      (congrArg (· ≫ σ' _) (clauseWhisker_inv_app T S κS τ _).symm)
  · rw [clauseWhisker_hom_app]
    exact clauseUnit_postcompose T S α (eqToIso (j _)).hom h₂ (hη _)

/-- The zero clause is carried along a square of functors. -/
theorem ZeroClauseFor.postcompose
    {c : X.toSchPseudofunctor.CoGrothendieck ⥤ D} {zs : D ⥤ E} {p : E ⥤ D}
    {ζ : ∀ y : E, qA.obj (sec y) ⟶ zs.obj (p.obj y)}
    {κA : map A.action ⋙ m ≅ d ⋙ qA}
    {κS : map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} _ π) ⋙ m ≅ d ⋙ qS}
    {zero₁ : map A.zeroSection ⋙ m ≅ c ⋙ zs} {proj₁ : map π ⋙ c ≅ m ⋙ p}
    (h : ZeroClauseFor (A := A) m d qA qS sec σ c zs p ζ κA κS zero₁ proj₁)
    (T : E ⥤ F) (S : E' ⥤ F') {qA' qS' : F' ⥤ F} {sec' : F → F'}
    {σ' : ∀ y : F, y ⟶ qS'.obj (sec' y)} {zs' : D ⥤ F} {p' : F ⥤ D}
    {ζ' : ∀ y : F, qA'.obj (sec' y) ⟶ zs'.obj (p'.obj y)}
    (α : qA ⋙ T ≅ S ⋙ qA') (τ : qS ⋙ T ≅ S ⋙ qS') (γ : zs ⋙ T ≅ zs') (ϖ : p ≅ T ⋙ p')
    (j : ∀ z : E, S.obj (sec z) = sec' (T.obj z))
    (hσ : ∀ z, T.map (σ z) ≫ τ.hom.app (sec z) ≫ qS'.map (eqToIso (j z)).hom = σ' (T.obj z))
    (hζ : ∀ z, T.map (ζ z) ≫ γ.hom.app (p.obj z) ≫ zs'.map (ϖ.hom.app z) =
      α.hom.app (sec z) ≫ qA'.map (eqToIso (j z)).hom ≫ ζ' (T.obj z)) :
    ZeroClauseFor (A := A) (m ⋙ T) (d ⋙ S) qA' qS' sec' σ' c zs' p' ζ'
      ((Functor.associator _ m T).symm ≪≫ Functor.isoWhiskerRight κA T ≪≫
        Functor.associator d qA T ≪≫ Functor.isoWhiskerLeft d α ≪≫
        (Functor.associator d S qA').symm)
      ((Functor.associator _ m T).symm ≪≫ Functor.isoWhiskerRight κS T ≪≫
        Functor.associator d qS T ≪≫ Functor.isoWhiskerLeft d τ ≪≫
        (Functor.associator d S qS').symm)
      ((Functor.associator _ m T).symm ≪≫ Functor.isoWhiskerRight zero₁ T ≪≫
        Functor.associator c zs T ≪≫ Functor.isoWhiskerLeft c γ)
      (proj₁ ≪≫ Functor.isoWhiskerLeft m ϖ ≪≫ (Functor.associator m T p').symm) := by
  constructor
  intro U y
  obtain ⟨u, h₁, h₂⟩ := h.out U y
  refine ⟨S.mapIso u ≪≫
    eqToIso (j (m.obj ((ι N.toSchPseudofunctor U).obj y))), ?_, ?_⟩
  · exact (clauseProjection_postcompose T S τ (eqToIso (j _)).hom h₁ (hσ _)).trans
      (congrArg (· ≫ σ' _) (clauseWhisker_inv_app T S κS τ _).symm)
  · rw [clauseWhisker_hom_app, clauseWhisker_zero_app, clauseWhisker_projection_app]
    exact clauseZero_postcompose T S α γ (eqToIso (j _)).hom (ϖ.hom.app _) h₂ (hζ _)

end gen
end HodgeAtoms
