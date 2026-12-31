module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.transfer_trunc
public section
open CategoryTheory CochainComplex DerivedCategory
universe w
namespace HodgeAtoms
open HomologicalComplex
variable {B B' : Type*} [Category* B] [Category* B'] [Abelian B] [Abelian B']
    [HasDerivedCategory B] [HasDerivedCategory B'] [IsGrothendieckAbelian.{w} B']
    (F : B ⥤ B') [F.Additive] (G : DerivedCategory B ⥤ DerivedCategory B')
    [G.CommShift ℤ] [G.IsTriangulated]
    (hG : ∀ (Z : DerivedCategory B) (m : ℤ), Z.IsLE m → (G.obj Z).IsLE m)
    (η : Q ⋙ G ≅ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
    {K L X Y Y' : CochainComplex B ℤ}
    {d : X ⟶ Y} {d' : X ⟶ Y'}
    {p : Q.obj Y ⟶ Q.obj Y'} {k : Q.obj (mappingCone d) ⟶ Q.obj (mappingCone d')}
    [IsIso ((TStructure.t.truncGE (-1)).map p)] [IsIso ((TStructure.t.truncGE (-1)).map k)]
include hG

theorem coneSpecialization_chartAdjust
    (h : CoherentConeMap d d' (𝟙 _) p k)
    {P C : B} {ρ : Q.obj (mappingCone d) ⟶ (DerivedCategory.singleFunctor B (-1)).obj C}
    {ρ' : Q.obj (mappingCone d') ⟶ (DerivedCategory.singleFunctor B (-1)).obj C}
    (hk : k ≫ ρ' = ρ)
    [K.IsStrictlyLE 0] (f : K ⟶ L) [IsIso (f.f 0)] (g : L.X (-1) ⟶ P)
    (hg : ∀ i, (ComplexShape.up ℤ).Rel i (-1) → L.d i (-1) ≫ g = 0)
    (w : f ≫ mkHomToSingle g hg = 0) (l : P ⟶ C)
    {a : Q.obj K ⟶ Q.obj X} {b : Q.obj L ⟶ Q.obj Y}
    {c : Q.obj (mappingCone f) ⟶ Q.obj (mappingCone d')}
    (hc : CoherentConeMap f d' a (b ≫ p) c)
    (eq : Q.map (mappingCone.descShortComplex (ShortComplex.mk f (mkHomToSingle g hg) w)) ≫
      ((singleFunctorIsoCompQ B (-1)).app P).inv ≫ (DerivedCategory.singleFunctor B (-1)).map l =
        c ≫ ρ') {I J : B'} (i : I ⟶ J) (q : J ⟶ F.obj C) :
    let R := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let e := η.app (mappingCone d) ≪≫ Q.mapIso (mappingCone.mapHomologicalComplexIso d F)
    let S := CochainComplex.singleFunctor B' (-1)
    let j := singleMapHomologicalComplex F (ComplexShape.up ℤ) (-1)
    let z := G.mapIso ((singleFunctorIsoCompQ B (-1)).app C) ≪≫
      η.app ((CochainComplex.singleFunctor B (-1)).obj C) ≪≫ Q.mapIso (j.app C)
    ∀ {A B₁ D}, CoherentConeMap (R.map d) (S.map i) A B₁ D →
      ∀ (w' : S.map i ≫ S.map q = 0),
      D ≫ Q.map (mappingCone.descShortComplex (ShortComplex.mk (S.map i) (S.map q) w')) =
        e.inv ≫ G.map ρ ≫ z.hom →
      ∀ (u : R.obj K ⟶ S.obj I) (v : R.obj L ⟶ S.obj J),
        Q.map u = (η.app K).inv ≫ G.map a ≫ (η.app X).hom ≫ A →
        Q.map v = (η.app L).inv ≫ G.map b ≫ (η.app Y).hom ≫ B₁ →
        ∃ (hg' : ∀ n, (ComplexShape.up ℤ).Rel n (-1) → (R.obj L).d n (-1) ≫ F.map g = 0)
          (v' : R.obj L ⟶ S.obj J), Nonempty (Homotopy v' v) ∧ R.map f ≫ v' = u ≫ S.map i ∧
          v' ≫ S.map q = mkHomToSingle (F.map g) hg' ≫ S.map (F.map l) := by
  intro R e S j z A B₁ D hD w' hp u v hu hv
  let q₁ := Q.map (mappingCone.descShortComplex (ShortComplex.mk (S.map i) (S.map q) w'))
  have ge (M : B') : (Q.obj (S.obj M)).IsGE (-1) :=
    (isGE_Q_obj_iff _ _).mpr (by dsimp [S]; infer_instance)
  obtain ⟨b',c',hc',hb',ec'⟩ := coneSpecialization_transferTrunc F G hG η h hk
    (Z := Q.obj (S.obj (F.obj C))) z.hom q₁ hD hp
  let ef := η.app (mappingCone f) ≪≫ Q.mapIso (mappingCone.mapHomologicalComplexIso f F)
  let ed := η.app (mappingCone d') ≪≫ Q.mapIso (mappingCone.mapHomologicalComplexIso d' F)
  let m := ef.inv ≫ G.map c ≫ ed.hom
  have hm : CoherentConeMap (R.map f) (S.map i) (Q.map u) (Q.map v) (m ≫ c') := by
    have hv' : Q.map v = ((η.app L).inv ≫ G.map (b ≫ p) ≫ (η.app Y').hom) ≫ b' := by
      rw [hv,← hb',G.map_comp]
      simp only [Category.assoc,Iso.hom_inv_id_assoc]
    rw [hu,hv',← Category.assoc (G.map a),← Category.assoc]
    exact (hc.transfer F G η).comp hc'
  obtain ⟨hh,ww,ee⟩ := coneSpecialization_transferEquation F G η f g hg w l
  have : IsIso ((R.map f).f 0) := by change IsIso (F.map (f.f 0)); infer_instance
  have : CochainComplex.IsStrictlyLE (R.obj K) 0 := by unfold R; infer_instance
  refine ⟨hh,coneSpecialization_coherentAdjust (R.map f) (F.map g) hh i q (F.map l) u v hm ww w' ?_⟩
  let s := singleFunctorIsoCompQ B' (-1)
  have es : (s.app (F.obj P)).inv ≫ (DerivedCategory.singleFunctor B' (-1)).map (F.map l) =
      Q.map (S.map (F.map l)) ≫ (s.app (F.obj C)).inv := (s.inv.naturality (F.map l)).symm
  rw [es,← Category.assoc,ee,eq,G.map_comp]
  change _ = (m ≫ c') ≫ q₁ ≫ _
  rw [Category.assoc m,← Category.assoc c',ec']
  unfold m
  simp only [ed,Category.assoc,Iso.hom_inv_id_assoc]
  rfl
end HodgeAtoms
