module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_quotient_arrow

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

/-- If the torsor arrow carrying the distinguished section and additional
marking is unique and presentation arrows lift uniquely, arrows evaluated
at the section lift uniquely over the same map of bases. -/
theorem pointedTorsorSectionBijective {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {D : Type*} [Category D] (W : D ⥤ StackActionQuotientTotal G A)
    (s : PointedTorsorFamily (G := G) (W ⋙ Pseudofunctor.CoGrothendieck.forget _)) :
    let X (a : D) : F.CoGrothendieck :=
      ⟨(W.obj a).base.base, coherentEquivariantMap_at G A
        ((torsorTotalSpace G).obj (W.obj a).base) _ (s.sec a) (W.obj a).fiber⟩
    ∃ (L : D ⥤ F.CoGrothendieck) (h : ∀ a, L.obj a = X a),
      (∀ {a b} (f : a ⟶ b),
        (eqToHom (h a).symm ≫ L.map f ≫ eqToHom (h b)).base = (W.map f).base.base) ∧
      ∀ {a b : D} {I : Type*} (f : I → (a ⟶ b))
        (p : (W.obj a).base.base ⟶ (W.obj b).base.base)
        (P : ((W.obj a).base ⟶ (W.obj b).base) → Prop),
        (∃! t : (W.obj a).base ⟶ (W.obj b).base, t.base = p ∧
          s.sec a ≫ ((torsorTotalSpace G).map t).hom = p ≫ s.sec b ∧ P t) →
        (∀ i, P (W.map (f i)).base) →
        (∀ n : W.obj a ⟶ W.obj b, n.base.base = p → P n.base →
          ∃! i, W.map (f i) = n) →
        ∀ g : X a ⟶ X b, g.base = p →
          ∃! i, eqToHom (h a).symm ≫ L.map (f i) ≫ eqToHom (h b) = g := by
  intro X
  obtain ⟨L,h,hb,hl⟩ := pointedTorsorSectionArrow G A hF W s
  refine ⟨L,h,hb,?_⟩
  intro a b I f p P ht hp hn g hg
  obtain ⟨t,⟨ht,hs,hP⟩,hu⟩ := ht
  subst ht
  obtain ⟨n,hn',he⟩ := hl t hs g hg
  obtain ⟨i,hi,hi'⟩ := hn n (by rw [hn']) (by rw [hn']; exact hP)
  refine ⟨i, ((he _).mp hi).2, ?_⟩
  intro j hj
  apply hi'
  refine (he _).mpr ⟨hu _ ?_,hj⟩
  have hbase := hb (f j)
  rw [hj, hg] at hbase
  refine ⟨hbase.symm,?_,hp j⟩
  rw [hbase]
  exact s.sec_map (f j)

end HodgeAtoms.Stack
