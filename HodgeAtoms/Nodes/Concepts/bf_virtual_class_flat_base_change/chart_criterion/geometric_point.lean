module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_beta

public section

open CategoryTheory Opposite
namespace HodgeAtoms.Stack

universe w t s

/-- The image of a restricted tautological chart point is the tautological
point restricted along the composite test map. -/
theorem geometricChartComparison_point_map
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    {E : Type t} [Category.{s} E] (p : E ⥤ C) (q : E ⥤ D)
    (v : GeometricMorphism J K)
    (d : v.R ⋙ sheafToPresheaf J (Type w) ⋙
        (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    (A W : E) (f : A ⟶ W)
    (x : (v.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (p.obj A)))).obj.obj (op (q.obj A)))
    (y : (v.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (p.obj W)))).obj.obj (op (q.obj W)))
    (hx : (geometricChartComparison p q v d A).hom.app (op (q.obj A)) x =
      ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj (q.obj A))).app (op (q.obj A)) (𝟙 _))
    (hy : (geometricChartComparison p q v d W).hom.app (op (q.obj W)) y =
      ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj (q.obj W))).app (op (q.obj W)) (𝟙 _))
    {T : D} (g : T ⟶ q.obj A) :
    (v.L.map ((presheafToSheaf J (Type w)).map (yoneda.map (p.map f)))).hom.app (op T)
      ((v.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (p.obj A)))).obj.map g.op x) =
    (v.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (p.obj W)))).obj.map (g ≫ q.map f).op y := by
  let VW := (presheafToSheaf K (Type w)).obj (yoneda.obj (q.obj W))
  let b := v.L.map ((presheafToSheaf J (Type w)).map (yoneda.map (p.map f)))
  let c := geometricChartComparison p q v d W
  let : IsIso c := geometricChartComparison_isIso p q v d W
  have hu2 : ConcreteCategory.hom
        (((sheafificationAdjunction K (Type w)).unit.app
          (yoneda.obj (q.obj W))).app (op (q.obj A))) (q.map f)
      = ((sheafToPresheaf K (Type w)).obj VW).map (q.map f).op
          (ConcreteCategory.hom
            (((sheafificationAdjunction K (Type w)).unit.app
              (yoneda.obj (q.obj W))).app (op (q.obj W))) (𝟙 (q.obj W))) := by
    have h := ConcreteCategory.congr_hom
      (((sheafificationAdjunction K (Type w)).unit.app
          (yoneda.obj (q.obj W))).naturality (q.map f).op)
      (𝟙 (q.obj W))
    simpa using h
  have hu1 : ConcreteCategory.hom
        (((sheafificationAdjunction K (Type w)).unit.app
          (yoneda.obj (q.obj W))).app (op (q.obj A))) (q.map f)
      = ConcreteCategory.hom
          (((sheafToPresheaf K (Type w)).map
            ((presheafToSheaf K (Type w)).map (yoneda.map (q.map f)))).app
          (op (q.obj A)))
          (ConcreteCategory.hom
            (((sheafificationAdjunction K (Type w)).unit.app
              (yoneda.obj (q.obj A))).app (op (q.obj A))) (𝟙 (q.obj A))) := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        ((sheafificationAdjunction K (Type w)).unit.naturality
          (yoneda.map (q.map f))) (op (q.obj A))) (𝟙 (q.obj A))
    simpa only [NatTrans.comp_app_apply, Functor.id_map, Functor.comp_map,
      yoneda_map_app, TypeCat.ofHom_apply, Category.id_comp] using h
  have he : b.hom.app (op (q.obj A)) x =
      (v.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (p.obj W)))).obj.map (q.map f).op y := by
    let e := ((sheafToPresheaf K (Type w)).mapIso (asIso c)).app (op (q.obj A))
    apply (isIso_iff_bijective e.hom).mp inferInstance |>.injective
    have h := congrArg (fun r : v.L.obj ((presheafToSheaf J (Type w)).obj
        (yoneda.obj (p.obj A))) ⟶ VW => r.hom.app (op (q.obj A)) x)
      (geometricChartComparison_natural p q v d A W f)
    change c.hom.app _ (b.hom.app _ x) = _ at h
    refine h.trans ?_
    refine Eq.trans (congrArg (fun z => ((presheafToSheaf K (Type w)).map
      (yoneda.map (q.map f))).hom.app (op (q.obj A)) z) hx) ?_
    refine hu1.symm.trans (hu2.trans ?_)
    rw [← hy]
    exact (NatTrans.naturality_apply c.hom (q.map f).op y).symm
  refine (NatTrans.naturality_apply b.hom g.op x).trans ?_
  rw [he, op_comp, Functor.map_comp]
  rfl

end HodgeAtoms.Stack
